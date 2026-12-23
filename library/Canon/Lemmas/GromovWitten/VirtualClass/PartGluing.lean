/-
The marked domain of a fixed map is glued from the curves at the vertices and from spheres.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Existence
import Canon.Lemmas.GromovWitten.Hodge.GlueLimit

/-!
# The marked domain of a fixed map

A stable map is put together along a numbered graph.  Its domain gets further marked points, at
least three on every cover, and becomes a stable curve.  This curve is glued from the stable curves
at the vertices and from one marked sphere for every cover, and only the curves at the vertices are
not determined by the graph and by the places of the marked points.

## Main definitions

* `GromovWitten.FixedMaps.PartPoint`: the places.
* `GromovWitten.FixedMaps.IsPartGluing`: the marked domain is glued from the parts.

## Main results

* `GromovWitten.FixedMaps.exists_isPartGluing`
-/

open Function Set Topology GromovWitten.TorusKnotBrane StableMappingClass.Moduli RiemannSurface
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

/-- Maps that show a stable curve as a gluing with labels. -/
theorem RiemannSurface.IsGluingBy.isGluing {g n : ℕ} {C : StableNodalCurve g n} {ι : Type}
    {gs ns : ι → ℕ} {Cs : ∀ v, StableNodalCurve (gs v) (ns v)}
    {joins : Set (Sym2 (Σ v, Fin (ns v)))} {leg : Fin n → Σ v, Fin (ns v)}
    {i : ∀ v, (Cs v).carrier → C.carrier} (h : IsGluingBy C Cs joins leg i) :
    C.IsGluing Cs joins leg :=
  ⟨h.covers, i, fun v => ⟨h.mdifferentiable v, h.isOpenEmbedding v⟩, h.bijective, h.nodePairs_eq,
    h.mark_eq⟩

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b)
  (N : Fin a ⊕ Fin b → ℕ)

/-- The **places** on a fixed map: the marked points of the curves at the vertices, and the points
of the covers. -/
abbrev PartPoint : Type :=
  (Σ v : {v // ¬ IsPoint Γ m v}, Fin (N v)) ⊕ Fin e × OnePoint ℂ

/-- The pairs of places that become nodes. -/
def partNodes : Set (Sym2 (PartPoint Γ m N)) :=
  {z | (∃ (v : {v // ¬ IsPoint Γ m v}) (x : Fin (N v)) (s : Fin e × Bool),
      (slots Γ m v)[(x : ℕ)]? = some (.inl s) ∧ z = s(.inl ⟨v, x⟩, .inr (s.1, endPoint s.2))) ∨
    ∃ s t, s ≠ t ∧ slotVertex Γ m (.inl s) = slotVertex Γ m (.inl t) ∧
      IsPoint Γ m (slotVertex Γ m (.inl s)) ∧
      z = s(.inr (s.1, endPoint s.2), .inr (t.1, endPoint t.2))}

variable {Γ m N} {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)} {f : StableMap g (h + n) d}

/-- The point of the map at a place. -/
def pointAt (C : ∀ v, StableNodalCurve (Γ.genus v) (N v)) {X : Type} (i : ∀ v, (C v).carrier → X)
    (j : Fin e → OnePoint ℂ → X) : PartPoint Γ m N → X :=
  Sum.elim (fun p => i p.1 ((C p.1).mark p.2)) fun p => j p.1 p.2

variable {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier}

/-- The nodes of a fixed map are those of the curves at the vertices and those that join parts. -/
theorem IsAssembly.nodePairs_eq (hA : IsAssembly Γ m C f i j) :
    f.curve.nodePairs = (⋃ v : {v // ¬ IsPoint Γ m v}, Sym2.map (i v) '' (C v).nodePairs) ∪
      Sym2.map (pointAt C i j) '' partNodes Γ m N := by
  ext z
  rw [hA.mem_nodePairs]
  refine or_congr ?_ ⟨?_, ?_⟩
  · simp only [mem_iUnion, Subtype.exists, exists_prop]
  · rintro (⟨v, x, s, hv, hx, rfl⟩ | ⟨s, t, hst, h, hs, rfl⟩)
    · exact ⟨_, .inl ⟨⟨v, hv⟩, x, s, hx, rfl⟩, rfl⟩
    · exact ⟨_, .inr ⟨s, t, hst, h, hs, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, x, s, hx, rfl⟩ | ⟨s, t, hst, h, hs, rfl⟩, rfl⟩
    · exact .inl ⟨v, x, s, v.2, hx, rfl⟩
    · exact .inr ⟨s, t, hst, h, hs, rfl⟩

/-- The places of the marked points of a fixed map. -/
theorem exists_markPlace (hN : ∀ v, ¬ IsPoint Γ m v → (slots Γ m v).length = N v)
    (hpt : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v) :
    ∃ M : Fin (h + n) → PartPoint Γ m N,
      (∀ (v : {v // ¬ IsPoint Γ m v}) (x : Fin (N v)) y,
        (slots Γ m v)[(x : ℕ)]? = some (.inr y) → M y = .inl ⟨v, x⟩) ∧
      ∀ {C f i j}, IsAssembly Γ m C f i j → ∀ y, f.curve.mark y = pointAt C i j (M y) := by
  have key (y : Fin (h + n)) : ∃ p : PartPoint Γ m N,
      (∀ (v : {v // ¬ IsPoint Γ m v}) (x : Fin (N v)),
        (slots Γ m v)[(x : ℕ)]? = some (.inr y) → p = .inl ⟨v, x⟩) ∧
      ∀ {C f i j}, IsAssembly Γ m C f i j → f.curve.mark y = pointAt C i j p := by
    by_cases hy : IsPoint Γ m (slotVertex Γ m (.inr y))
    · obtain ⟨s, hs⟩ := hpt _ hy
      exact ⟨.inr (s.1, endPoint s.2), fun v x hx => absurd (slotVertex_of_getElem? hx ▸ hy) v.2,
        fun hA => hA.mark_cover y s hs.symm (hs ▸ hy)⟩
    · obtain ⟨x, hx, h⟩ := exists_getElem?_slots (Γ := Γ) (m := m) (.inr y)
      rw [hN _ hy] at hx
      refine ⟨.inl ⟨⟨_, hy⟩, x, hx⟩, fun ⟨v, hv⟩ x' hx' => ?_,
        fun hA => hA.mark_curve _ ⟨x, hx⟩ y hy h⟩
      obtain rfl := slotVertex_of_getElem? hx'
      rw [Fin.ext (a := ⟨x, hx⟩) ((List.getElem?_inj ((hN _ hy).symm ▸ hx) nodup_slots).1
        (h.trans hx'.symm))]
  choose M hM hM' using key
  exact ⟨M, fun v x y => hM y v x, fun hA y => hM' y hA⟩

variable (Γ m N) in
/-- The number of marked points of a part. -/
abbrev partMarks (N' : Fin e → ℕ) : PartIndex Γ m → ℕ :=
  Sum.elim (fun v => N v) N'

/-- The parts of a fixed map: the curves at the vertices and spheres. -/
def parts {N' : Fin e → ℕ} (C : ∀ v, StableNodalCurve (Γ.genus v) (N v))
    (B : ∀ k, StableNodalCurve 0 (N' k)) (p : PartIndex Γ m) :
    StableNodalCurve (partGenus Γ m p) (partMarks Γ m N N' p) :=
  Sum.rec (motive := fun p => StableNodalCurve (partGenus Γ m p) (partMarks Γ m N N' p))
    (fun v => C v) B p

/-- The isomorphism `E` shows the domain of an assembled map as a stable curve `D` that is **glued
from its parts**, the curves `C v` at the vertices and spheres `B k` with coordinates `β k`, by the
maps `I`. -/
structure IsPartGluing {r : ℕ} {D : StableNodalCurve g r}
    (E : Biholomorph D.carrier f.curve.carrier) (i : ∀ v, (C v).carrier → f.curve.carrier)
    (j : Fin e → OnePoint ℂ → f.curve.carrier)
    {N' : Fin e → ℕ} {B : ∀ k, StableNodalCurve 0 (N' k)}
    (β : ∀ k, Biholomorph (OnePoint ℂ) (B k).carrier)
    (joins : Set (Sym2 (Σ p, Fin (partMarks Γ m N N' p))))
    (leg : Fin r → Σ p, Fin (partMarks Γ m N N' p)) (I : ∀ p, (parts C B p).carrier → D.carrier) :
    Prop extends IsGluingBy D (parts C B) joins leg I where
  curve : ∀ v x, E.toEquiv (I (.inl v) x) = i v x
  cover : ∀ k z, E.toEquiv (I (.inr k) ((β k).toEquiv z)) = j k z

/-- **The marked domain of a fixed map is glued** from the curves at the vertices and from spheres.
The spheres and the way of gluing depend on the places of the marked points only. -/
theorem exists_isPartGluing (hN : ∀ v, ¬ IsPoint Γ m v → (slots Γ m v).length = N v) {r : ℕ}
    (P : Fin r → PartPoint Γ m N)
    (hP : ∀ (v : {v // ¬ IsPoint Γ m v}) (x : Fin (N v)) y,
      (slots Γ m v)[(x : ℕ)]? = some (.inr y) → .inl ⟨v, x⟩ ∈ range P)
    (h3 : ∀ k, ∃ t : Fin 3 → OnePoint ℂ, Injective t ∧ ∀ l, .inr (k, t l) ∈ range P) :
    ∃ (N' : Fin e → ℕ) (B : ∀ k, StableNodalCurve 0 (N' k))
      (β : ∀ k, Biholomorph (OnePoint ℂ) (B k).carrier) (joins : Set (Sym2 _))
      (leg : Fin r → Σ p, Fin (partMarks Γ m N N' p)),
      ∀ {C f i j}, IsAssembly Γ m C f i j → ∀ (D : StableNodalCurve g r)
        (E : Biholomorph D.carrier f.curve.carrier),
        Sym2.map E.toEquiv '' D.nodePairs = f.curve.nodePairs →
          (∀ l, E.toEquiv (D.mark l) = pointAt C i j (P l)) →
            ∃ I, IsPartGluing E i j β joins leg I := by
  classical
  -- the special points of a cover
  let S (k : Fin e) : Set (OnePoint ℂ) :=
    {z | .inr (k, z) ∈ range P ∨ ∃ s ∈ partNodes Γ m N, .inr (k, z) ∈ s}
  have hS (k) : (S k).Finite := by
    refine ((((finite_range P).preimage (f := fun z => .inr (k, z)) fun z _ z' _ hz =>
      (Prod.mk.inj (Sum.inr_injective hz)).2)).union (finite_range endPoint)).subset ?_
    rintro z (hz | ⟨s, ⟨v, x, s, -, rfl⟩ | ⟨s, t, -, -, -, rfl⟩, hz⟩)
    · exact .inl hz
    · rcases Sym2.mem_iff.1 hz with hz | hz
      · cases hz
      · exact .inr ⟨_, (Prod.mk.inj (Sum.inr_injective hz)).2.symm⟩
    · rcases Sym2.mem_iff.1 hz with hz | hz <;>
        exact .inr ⟨_, (Prod.mk.inj (Sum.inr_injective hz)).2.symm⟩
  have hS3 (k) : 3 ≤ Nat.card (S k) := by
    have := (hS k).to_subtype
    obtain ⟨t, ht, h⟩ := h3 k
    simpa using Nat.card_le_card_of_injective (fun l => (⟨t l, .inl (h l)⟩ : S k)) fun l l' hl =>
      ht (congrArg Subtype.val hl)
  have := fun k => (hS k).to_subtype
  let t (k) : Fin (Nat.card (S k)) ≃ S k := (Finite.equivFin _).symm
  choose B β hB hβ using fun k => exists_markedSphere (hS3 k)
    (Subtype.val_injective.comp (t k).injective)
  -- the place of a marked point of a part
  let pl (q : Σ p, Fin (partMarks Γ m N (fun k => Nat.card (S k)) p)) : PartPoint Γ m N :=
    Sum.rec (motive := fun p => Fin (partMarks Γ m N (fun k => Nat.card (S k)) p) →
      PartPoint Γ m N) (fun v x => .inl ⟨v, x⟩) (fun k l => .inr (k, t k l)) q.1 q.2
  have hpl : Injective pl := by
    rintro ⟨v | k, x⟩ ⟨w | l, y⟩ hxy
    · exact congrArg (fun p : Σ v : {v // ¬ IsPoint Γ m v}, Fin (N v) =>
        (⟨.inl p.1, p.2⟩ : Σ p, Fin (partMarks Γ m N (fun k => Nat.card (S k)) p)))
          (Sum.inl_injective hxy)
    · cases hxy
    · cases hxy
    · obtain ⟨rfl, h⟩ := Prod.mk.inj (Sum.inr_injective hxy)
      exact Sigma.ext rfl (heq_of_eq ((t k).injective (Subtype.ext h)))
  have hmem (x) : x ∈ range pl ↔ x ∈ range P ∨ ∃ s ∈ partNodes Γ m N, x ∈ s := by
    rcases x with ⟨v, x⟩ | ⟨k, z⟩
    · refine iff_of_true ⟨⟨.inl v, x⟩, rfl⟩ ?_
      have hlt : (x : ℕ) < (slots Γ m v).length := (hN v v.2).symm ▸ x.2
      have hx := List.getElem?_eq_getElem hlt
      rcases h : (slots Γ m v)[(x : ℕ)] with s | y
      · exact .inr ⟨_, .inl ⟨v, x, s, hx.trans (congrArg some h), rfl⟩, Sym2.mem_mk_left _ _⟩
      · exact .inl (hP v x y (hx.trans (congrArg some h)))
    · refine ⟨?_, fun hz => ⟨⟨.inr k, (t k).symm ⟨z, hz⟩⟩, ?_⟩⟩
      · rintro ⟨⟨v | l, x⟩, hx⟩
        · cases hx
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective hx)
          exact (t l x).2
      · exact congrArg (fun z : S k => Sum.inr (k, (z : OnePoint ℂ))) ((t k).apply_symm_apply _)
  choose leg hleg using fun l => (hmem (P l)).2 (.inl ⟨l, rfl⟩)
  have hpair : Sym2.map pl '' (Sym2.map pl ⁻¹' partNodes Γ m N) = partNodes Γ m N := by
    refine image_preimage_eq_of_subset fun z hz => ?_
    induction z using Sym2.ind with | _ x y
    obtain ⟨q, rfl⟩ := (hmem x).2 (.inr ⟨_, hz, Sym2.mem_mk_left _ _⟩)
    obtain ⟨q', rfl⟩ := (hmem y).2 (.inr ⟨_, hz, Sym2.mem_mk_right _ _⟩)
    exact ⟨s(q, q'), rfl⟩
  refine ⟨_, B, β, Sym2.map pl ⁻¹' partNodes Γ m N, leg, fun {C f i j} hA D E hE hD => ?_⟩
  let I (p : PartIndex Γ m) : (parts C B p).carrier → D.carrier := fun x =>
    E.toEquiv.symm (Sum.rec (motive := fun p => (parts C B p).carrier → f.curve.carrier)
      (fun v => i v) (fun k => j k ∘ (β k).toEquiv.symm) p x)
  have hI (q) : I q.1 ((parts C B q.1).mark q.2) = E.toEquiv.symm (pointAt C i j (pl q)) := by
    obtain ⟨v | k, x⟩ := q
    · rfl
    · exact congrArg (fun z => E.toEquiv.symm (j k z)) ((β k).toEquiv.symm_apply_eq.2 (hβ k x))
  refine ⟨I, ⟨⟨?_, ?_, ?_, ?_⟩, fun q => ?_, fun l => ?_⟩, fun v x => E.toEquiv.apply_symm_apply _,
    fun k z => (E.toEquiv.apply_symm_apply _).trans
      (congrArg (j k) ((β k).toEquiv.symm_apply_apply z))⟩
  · rintro (v | k)
    exacts [E.mdifferentiable_invFun.comp (hA.curve v v.2).1,
      E.mdifferentiable_invFun.comp ((hA.cover k).1.comp (β k).mdifferentiable_invFun)]
  · rintro (v | k)
    exacts [(biholHomeomorph E).symm.isOpenEmbedding.comp (hA.curve v v.2).2.1,
      (biholHomeomorph E).symm.isOpenEmbedding.comp ((hA.cover k).2.1.comp
        (biholHomeomorph (β k)).symm.isOpenEmbedding)]
  · refine (congrArg Bijective (funext ?_)).mp (E.toEquiv.symm.bijective.comp (hA.bijective.comp
      ((Equiv.sumSigmaDistrib fun p => (parts C B p).carrier).trans (Equiv.sumCongr (Equiv.refl _)
        ((Equiv.sigmaCongrRight fun k => (β k).toEquiv.symm).trans
          (Equiv.sigmaEquivProd _ _)))).bijective))
    rintro ⟨v | k, x⟩ <;> rfl
  · have hsymm : D.nodePairs = Sym2.map E.toEquiv.symm '' f.curve.nodePairs := by
      rw [← hE, ← image_comp, ← Sym2.map_comp, Equiv.symm_comp_self, Sym2.map_id, image_id]
    have h0 : ⋃ k, Sym2.map (I (.inr k)) '' (parts C B (.inr k)).nodePairs = ∅ :=
      iUnion_eq_empty.2 fun k => image_eq_empty.2 (hB k)
    rw [hsymm, hA.nodePairs_eq, image_union, image_iUnion, iUnion_sum, h0, union_empty]
    refine congrArg₂ _ (iUnion_congr fun v => ?_) ?_
    · rw [← image_comp, ← Sym2.map_comp]
      rfl
    · conv_lhs => rw [← hpair]
      rw [← image_comp, ← Sym2.map_comp, ← image_comp, ← Sym2.map_comp]
      exact congrArg (fun F => Sym2.map F '' _) (funext fun q => (hI q).symm)
  · rcases (hmem (pl q)).1 ⟨q, rfl⟩ with ⟨l, hl⟩ | ⟨s, hs, hq⟩
    · exact .inl ⟨l, hpl ((hleg l).trans hl)⟩
    · obtain ⟨z, hz, rfl⟩ := hpair.ge hs
      obtain ⟨q', hq', h⟩ := Sym2.mem_map.1 hq
      exact .inr ⟨z, hz, hpl h ▸ hq'⟩
  · rw [hI, hleg, ← hD, E.toEquiv.symm_apply_apply]

end GromovWitten.FixedMaps
