import Canon.Lemmas.GroupTheory.TreeAction.Extend
import Canon.Lemmas.GroupTheory.TreeAction.HandleAddition

/-!
# Handle addition for a group in pieces

A subgroup `G` of a group `P` is in pieces along an element `r` if it acts on a connected graph
with adjacencies kept by conjugates of `r` and pieces that are freely indecomposable with respect
to a peripheral set and `r`.  If `P` acts freely on the edges of a tree with one orbit of edges
and `G` moves all vertices of a connected part that it keeps, then `r` moves the part, what a
homomorphism kills of `G` is killed by `r`, and the image of `G` fixes a vertex in each tree with
free edges on which the peripheral set is elliptic.

## Main definitions

* `TreeAction.IsInPieces`: a subgroup in pieces along an element.

## Main results

* `TreeAction.IsInPieces.smul_ne`
* `TreeAction.IsInPieces.mem_normalClosure_of_map_eq_one`
* `TreeAction.IsInPieces.exists_smul_eq_map`
-/

open MulAction SimpleGraph TreeSpelling

universe u

namespace TreeAction

/-- The subgroup `G` acts on a connected graph in which adjacencies are kept by conjugates of `r`
and the pieces are indecomposable with respect to `Per` and `r`. -/
def IsInPieces {P : Type u} [Group P] (G : Subgroup P) (r : P) (Per : Set P) : Prop :=
  ∃ (hr : r ∈ G) (U : Type u) (_ : MulAction G U) (Γ : SimpleGraph U), Γ.Connected ∧
    (∀ ⦃u u'⦄, Γ.Adj u u' → ∃ g : G, g • u = u ∧ g • u' = u' ∧
      ∃ c : G, (MonoidHom.id G) g = c * ⟨r, hr⟩ * c⁻¹ ∨
        (MonoidHom.id G) g = c * ⟨r, hr⟩⁻¹ * c⁻¹) ∧
    ∀ (u : U) (Y : Type u) [MulAction G Y] (S : SimpleGraph Y), IsFreeOnEdges G S →
      (∀ g : G, g ∈ Subtype.val ⁻¹' Per → ∃ y : Y, g • y = y) →
      (∀ c : G, ∃ y : Y, (c * ⟨r, hr⟩ * c⁻¹) • y = y) →
      ∃ y : Y, ∀ g : G, g • u = u → (MonoidHom.id G) g • y = y

/-- A piece given by the cosets of an injective homomorphism. -/
theorem exists_smul_eq_of_coset {P B : Type u} [Group P] [Group B] {G : Subgroup P} {β : B →* P}
    (hβ : Function.Injective β) (hβG : ∀ c, β c ∈ G) (Q : Set B)
    (hpiece : ∀ (Y : Type u) [MulAction B Y] (S : SimpleGraph Y), IsFreeOnEdges B S →
      (∀ b ∈ Q, ∃ y : Y, b • y = y) → ∃ y : Y, ∀ b : B, b • y = y)
    {Y : Type u} [MulAction G Y] {S : SimpleGraph Y} (hS : IsFreeOnEdges G S)
    (hQ : ∀ b ∈ Q, ∃ y : Y, (⟨β b, hβG b⟩ : G) • y = y) (g : G) :
    ∃ y : Y, ∀ k : G, k • (g : G ⧸ β.range.subgroupOf G) = g → k • y = y := by
  let i : B →* G := β.codRestrict G hβG
  let : MulAction B Y := MulAction.compHom Y i
  have hSB : IsFreeOnEdges B S := ⟨hS.isTree, fun c x y h => hS.adj (i c) h,
    fun c x y h hc => hβ <| (congrArg Subtype.val (hS.eq_one (g := i c) h hc)).trans
      (map_one β).symm⟩
  obtain ⟨y, hy⟩ := hpiece Y S hSB hQ
  refine ⟨g • y, fun k hk => ?_⟩
  obtain ⟨c, hc⟩ : (g⁻¹ * k⁻¹ * g : G) ∈ β.range.subgroupOf G := by
    have := QuotientGroup.eq.1 (show ((k * g : G) : G ⧸ β.range.subgroupOf G) = g from hk)
    rwa [mul_inv_rev] at this
  have hk' : k = g * (i c)⁻¹ * g⁻¹ := by
    rw [show i c = g⁻¹ * k⁻¹ * g from Subtype.ext hc]; group
  rw [hk', mul_smul, mul_smul, inv_smul_smul,
    inv_smul_eq_iff.2 (show y = i c • y from (hy c).symm)]

namespace IsInPieces

variable {P : Type u} [Group P] {G : Subgroup P} {r : P} {Per : Set P}

/-- **The relator moves the part.** If the group fixes no vertex of a connected part that it
keeps, and the peripheral set is elliptic there, then the relator fixes none. -/
theorem smul_ne (hG : IsInPieces G r Per) (hr : r ≠ 1) {V : Type u} [MulAction P V]
    {T : SimpleGraph V} (hT : IsFreeOnEdges P T) {W : Set V} (hWc : (T.induce W).Preconnected)
    (hGW : ∀ g ∈ G, ∀ v ∈ W, g • v ∈ W) (hmove : ∀ v ∈ W, ∃ g ∈ G, g • v ≠ v)
    (hPer : ∀ p ∈ Per, ∃ v ∈ W, p • v = v) (v : V) (hv : v ∈ W) : r • v ≠ v := by
  intro hrv
  obtain ⟨hrG, U, _, Γ, hΓ, hkeep, hpieceG⟩ := hG
  let act : MulAction G W :=
    { smul := fun g w => ⟨(g : P) • (w : V), hGW _ g.2 _ w.2⟩
      one_smul := fun w => Subtype.ext (one_smul P (w : V))
      mul_smul := fun g h w => Subtype.ext (mul_smul (g : P) (h : P) (w : V)) }
  have hTW : IsFreeOnEdges G (T.induce W) :=
    ⟨⟨{ preconnected := hWc, nonempty := ⟨⟨v, hv⟩⟩ }, hT.isTree.isAcyclic.induce W⟩,
      fun g x y h => hT.adj (g : P) h,
      fun g x y h hg => Subtype.ext <| hT.eq_one (g := (g : P)) (show T.Adj (x : V) y from h)
        (congrArg (Sym2.map (Subtype.val : W → V)) hg)⟩
  obtain ⟨z, hz⟩ := exists_smul_eq_of_pieces (y₀ := (⟨v, hv⟩ : W)) (MonoidHom.id G) _ hΓ
    Function.surjective_id (fun h => hr (congrArg Subtype.val h)) hkeep hpieceG hTW
    (fun g hg => by
      obtain ⟨w, hw, h⟩ := hPer _ hg
      exact ⟨⟨w, hw⟩, Subtype.ext (show (g : P) • w = w from h)⟩)
    (Subtype.ext hrv)
  obtain ⟨g, hg, hgz⟩ := hmove z z.2
  exact hgz (congrArg Subtype.val (hz ⟨g, hg⟩))

/-- What a homomorphism kills in the group is killed by the relator, and fixes no vertex of the
part unless it is trivial. -/
theorem mem_normalClosure_of_map_eq_one (hG : IsInPieces G r Per) (hrG : r ∈ G) {P' : Type u}
    [Group P'] (π : P →* P') (hker : π.ker ≤ Subgroup.normalClosure {r}) (hr : r ≠ 1)
    {V : Type u} [MulAction P V] {T : SimpleGraph V} (hT : IsFreeOnEdges P T) {W : Set V}
    (hWc : (T.induce W).Preconnected) (hGW : ∀ g ∈ G, ∀ v ∈ W, g • v ∈ W)
    {a b : V} (ha : a ∈ W) (hb : b ∈ W)
    (hone : ∀ ⦃x y⦄, T.Adj x y → ∃ p : P, s(p • a, p • b) = s(x, y))
    (hW : ∀ ⦃x y⦄, T.Adj x y → x ∈ W → y ∈ W → ∀ p : P, p • x ∈ W → p • y ∈ W → p ∈ G)
    (hloc : ∀ v ∈ W, IsLocallyIndicable (stabilizer G v))
    (hmove : ∀ v ∈ W, ∃ g ∈ G, g • v ≠ v)
    (hPer : ∀ p ∈ Per, ∃ v ∈ W, p • v = v) (g : G) (hg : π g = 1) :
    g ∈ Subgroup.normalClosure ({⟨r, hrG⟩} : Set G) ∧
      ∀ v ∈ W, (g : P) • v = v → g = 1 := by
  revert g
  let rG : G := ⟨r, hrG⟩
  let act : MulAction G W :=
    { smul := fun g v => ⟨(g : P) • (v : V), hGW _ g.2 _ v.2⟩
      one_smul := fun v => Subtype.ext (one_smul P (v : V))
      mul_smul := fun g h v => Subtype.ext (mul_smul (g : P) (h : P) (v : V)) }
  have hTW : IsFreeOnEdges G (T.induce W) :=
    ⟨⟨{ preconnected := hWc, nonempty := ⟨⟨a, ha⟩⟩ }, hT.isTree.isAcyclic.induce W⟩,
      fun g x y h => hT.adj (g : P) h,
      fun g x y h hg => Subtype.ext <| hT.eq_one (g := (g : P)) (show T.Adj (x : V) y from h)
        (congrArg (Sym2.map (Subtype.val : W → V)) hg)⟩
  have hlocW : ∀ v : W, IsLocallyIndicable (stabilizer G v) := fun v => by
    rw [show stabilizer G v = stabilizer G (v : V) from Subgroup.ext fun g => by
      rw [mem_stabilizer_iff, mem_stabilizer_iff, Subtype.ext_iff]; rfl]
    exact hloc v v.2
  have hrfix : ∀ v : W, rG • v ≠ v := fun v hv => hG.smul_ne hr hT hWc hGW hmove
    hPer v v.2 (congrArg Subtype.val hv)
  have hfix : ∀ v ∈ W, ∀ g : G, (g : P) • v = v → g ∈ Subgroup.normalClosure ({rG} : Set G) →
      g = 1 := fun v hv g hgv hgN => Subgroup.mem_bot.1
    ((hTW.stabilizer_inf_normalClosure hlocW hrfix ⟨v, hv⟩).le ⟨Subtype.ext hgv, hgN⟩)
  intro g hg
  have hmem : g ∈ Subgroup.normalClosure ({rG} : Set G) := by
    refine normalClosure_inf_le G W hT.isTree hT.adj hGW ⟨a, ha⟩ hWc (fun x y h => ?_) hW
      ({rG} : Set G) hfix (by simpa [rG] using hker hg)
    obtain ⟨q, hq⟩ := hone h
    refine ⟨q⁻¹, ?_⟩
    rcases Sym2.eq_iff.1 hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by rw [← h1, inv_smul_smul]; exact ha, by rw [← h2, inv_smul_smul]; exact hb⟩
    · exact ⟨by rw [← h2, inv_smul_smul]; exact hb, by rw [← h1, inv_smul_smul]; exact ha⟩
  exact ⟨hmem, fun v hv hgv => hfix v hv g hgv hmem⟩

/-- **Handle addition in groups, for the image.** The image of the group fixes a vertex in each
tree with free edges on which it acts with the peripheral set elliptic. -/
theorem exists_smul_eq_map (hG : IsInPieces G r Per) {P' : Type u} [Group P'] (π : P →* P')
    (hker : π.ker ≤ Subgroup.normalClosure {r}) (hπr : π r = 1) (hr : r ≠ 1)
    {V : Type u} [MulAction P V] {T : SimpleGraph V} (hT : IsFreeOnEdges P T) {W : Set V}
    (hWc : (T.induce W).Preconnected) (hGW : ∀ g ∈ G, ∀ v ∈ W, g • v ∈ W)
    {a b : V} (hab : T.Adj a b) (ha : a ∈ W) (hb : b ∈ W)
    (hone : ∀ ⦃x y⦄, T.Adj x y → ∃ p : P, s(p • a, p • b) = s(x, y))
    (hW : ∀ ⦃x y⦄, T.Adj x y → x ∈ W → y ∈ W → ∀ p : P, p • x ∈ W → p • y ∈ W → p ∈ G)
    (hfg : ∀ v ∈ W, (stabilizer G v).FG)
    (hloc : ∀ v ∈ W, IsLocallyIndicable (stabilizer G v))
    (hmove : ∀ v ∈ W, ∃ g ∈ G, g • v ≠ v)
    (hPer : ∀ p ∈ Per, ∃ v ∈ W, p • v = v)
    {V' : Type u} [MulAction ↥(G.map π) V'] {T' : SimpleGraph V'}
    (hT' : IsFreeOnEdges ↥(G.map π) T')
    (hPer' : ∀ p ∈ Per, ∀ q : ↥(G.map π), (q : P') = π p → ∃ w : V', q • w = w) :
    ∃ w : V', ∀ q : ↥(G.map π), q • w = w := by
  revert V'
  let PerG : Set G := Subtype.val ⁻¹' Per
  obtain ⟨hrG, U, iU, Γ, hΓ, hkeep, hpieceG⟩ := id hG
  let rG : G := ⟨r, hrG⟩
  -- the part of the tree is a tree of the group of the tubed surface
  let act : MulAction G W :=
    { smul := fun g v => ⟨(g : P) • (v : V), hGW _ g.2 _ v.2⟩
      one_smul := fun v => Subtype.ext (one_smul P (v : V))
      mul_smul := fun g h v => Subtype.ext (mul_smul (g : P) (h : P) (v : V)) }
  have hTW : IsFreeOnEdges G (T.induce W) :=
    ⟨⟨{ preconnected := hWc, nonempty := ⟨⟨a, ha⟩⟩ }, hT.isTree.isAcyclic.induce W⟩,
      fun g x y h => hT.adj (g : P) h,
      fun g x y h hg => Subtype.ext <| hT.eq_one (g := (g : P)) (show T.Adj (x : V) y from h)
        (congrArg (Sym2.map (Subtype.val : W → V)) hg)⟩
  have hst : ∀ v : W, stabilizer G v = stabilizer G (v : V) := fun v => Subgroup.ext fun g => by
    rw [mem_stabilizer_iff, mem_stabilizer_iff, Subtype.ext_iff]
    rfl
  have hone' : ∀ ⦃x y : W⦄, (T.induce W).Adj x y →
      ∃ p ∈ [((⟨a, ha⟩ : W), (⟨b, hb⟩ : W))], ∃ g : G, s(g • p.1, g • p.2) = s(x, y) := by
    intro x y h
    obtain ⟨q, hq⟩ := hone h
    have hqW : q • a ∈ W ∧ q • b ∈ W := by
      rcases Sym2.eq_iff.1 hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [⟨h1 ▸ x.2, h2 ▸ y.2⟩, ⟨h1 ▸ y.2, h2 ▸ x.2⟩]
    exact ⟨_, List.mem_singleton_self _, ⟨q, hW hab ha hb q hqW.1 hqW.2⟩,
      Sym2.map.injective Subtype.val_injective hq⟩
  have hrG1 : rG ≠ 1 := fun h => hr (congrArg Subtype.val h)
  have hPerW : ∀ g ∈ PerG, ∃ v : W, g • v = v := by
    intro g hg
    obtain ⟨v, hv, h⟩ := hPer _ hg
    exact ⟨⟨v, hv⟩, Subtype.ext (show (g : P) • v = v from h)⟩
  have hlocW : ∀ v : W, IsLocallyIndicable (stabilizer G v) := fun v =>
    (hst v).symm ▸ hloc v v.2
  have hmoveW : ∀ v : W, ∃ g : G, g • v ≠ v := fun v => by
    obtain ⟨g, hg, hgv⟩ := hmove v v.2
    exact ⟨⟨g, hg⟩, fun h => hgv (congrArg Subtype.val h)⟩
  have hrfix : ∀ v : W, rG • v ≠ v := fun v hv => hG.smul_ne hr hT hWc hGW hmove
    hPer v v.2 (congrArg Subtype.val hv)
  -- what is killed in the filled side is killed by the relator
  have hker' : ∀ g : G, π g = 1 → g ∈ Subgroup.normalClosure ({rG} : Set G) := fun g hg =>
    (hG.mem_normalClosure_of_map_eq_one hrG π hker hr hT hWc hGW ha hb hone hW hloc hmove hPer g
      hg).1
  intro V' _ T' hT' hPer'
  let φ : G →* G.map π := π.subgroupMap G
  let : MulAction G V' := MulAction.compHom V' φ
  obtain ⟨w, hw⟩ := exists_smul_eq_of_handleAddition (MonoidHom.id G)
    (PerG) hΓ Function.surjective_id hrG1 hkeep hpieceG hTW _ hone'
    (fun v => (hst v).symm ▸ hfg v v.2) hlocW hPerW hmoveW hT'.isTree
    (fun g x y h => hT'.adj (φ g) h)
    (fun w => show φ rG • w = w by rw [show φ rG = 1 from Subtype.ext hπr, one_smul])
    (fun g x y h hg => hker' g (congrArg Subtype.val (hT'.eq_one h hg)))
    (fun g hg => hPer' _ hg (φ g) rfl)
  refine ⟨w, fun q => ?_⟩
  obtain ⟨g, rfl⟩ := π.subgroupMap_surjective G q
  exact hw g

end IsInPieces

end TreeAction
