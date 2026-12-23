/-
Points of a four-manifold joined by sets with a given image.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ExtendHomotopy
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Interpolate
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ThinChain

/-!
# Joins

Let the image of a path under a map of closed four-manifolds be deformed, with fixed ends and off a
closed set `K`, to a path in an open set `Ω`.  Then the map is homotopic to one with the same part
over `K` which sends a connected set about the path into `Ω`.  This is done for finitely many paths
at the same time.

## Main result

* `HandleCalculus.Gompf.exists_joins`
-/

open Set Function Filter Module Topology
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour}

/-- **Disjoint thin sets along paths.** -/
theorem exists_thin_chains {ι : Type*} [Finite ι] {R : ι → Set M.carrier} (hR : ∀ i, IsOpen (R i))
    {p q : ι → M.carrier} (hpq : Injective (Sum.elim p q)) (γ : ∀ i, Path (p i) (q i))
    (hγ : ∀ i t, γ i t ∈ R i) {Z : Set M.carrier} (hZ : IsThin (𝓡∂ 4) Z)
    {O : ι → Set (M.carrier × M.carrier)} (hO : ∀ i, IsOpen (O i))
    (hOd : ∀ i, ∀ x ∈ R i, (x, x) ∈ O i) :
    ∃ (X : ι → Set M.carrier) (u : ι → M.carrier → unitInterval), (∀ i, IsCompact (X i) ∧
      IsPreconnected (X i) ∧ p i ∈ X i ∧ q i ∈ X i ∧ X i ⊆ R i ∧ X i ∩ Z ⊆ {p i, q i} ∧
      ContinuousOn (u i) (X i) ∧ u i (p i) = 0 ∧ u i (q i) = 1 ∧
      ∀ x ∈ X i, (x, γ i (u i x)) ∈ O i) ∧ Pairwise (Disjoint on X) := by
  classical
  cases nonempty_fintype ι
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 4) M.carrier
  set S : Set M.carrier := range (Sum.elim p q) with hS
  have hSt : IsThin (𝓡∂ 4) S := by
    rw [hS, ← iUnion_singleton_eq_range]
    exact .iUnion fun i => isThin_singleton _
  have key : ∀ s : Finset ι, ∃ (X : ι → Set M.carrier) (u : ι → M.carrier → unitInterval),
      (∀ i ∈ s, IsCompact (X i) ∧ IsPreconnected (X i) ∧ IsThin (𝓡∂ 4) (X i) ∧ p i ∈ X i ∧
        q i ∈ X i ∧ X i ⊆ R i ∧ X i ∩ (Z ∪ S) ⊆ {p i, q i} ∧ ContinuousOn (u i) (X i) ∧
        u i (p i) = 0 ∧ u i (q i) = 1 ∧ ∀ x ∈ X i, (x, γ i (u i x)) ∈ O i) ∧
        ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (X i) (X j) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, fun _ _ => 0, by simp, by simp⟩
    | insert a s ha ih =>
      obtain ⟨X, u, hX, hXd⟩ := ih
      obtain ⟨Y, v, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_thin_chain (I := 𝓡∂ 4) (by simp)
        (fun x => BoundarylessManifold.isInteriorPoint) (hR a)
        (fun h => Sum.inl_ne_inr (hpq h)) (γ a) (hγ a)
        ((hZ.union hSt).union (.iUnion fun i : s => (hX i i.2).2.2.1)) (hO a) (hOd a)
      have hend : ∀ i ∈ s, ∀ y, y = p a ∨ y = q a → y ∉ X i := fun i hi y hy hyX => by
        have hne : i ≠ a := ne_of_mem_of_not_mem hi ha
        have hyS : y ∈ S := by
          rcases hy with rfl | rfl
          exacts [⟨.inl a, rfl⟩, ⟨.inr a, rfl⟩]
        rcases hy with rfl | rfl <;> rcases (hX i hi).2.2.2.2.2.2.1 ⟨hyX, .inr hyS⟩ with h | h
        · exact hne (Sum.inl_injective (hpq (a₁ := .inl a) (a₂ := .inl i) h)).symm
        · exact Sum.inl_ne_inr (hpq (a₁ := .inl a) (a₂ := .inr i) h)
        · exact Sum.inr_ne_inl (hpq (a₁ := .inr a) (a₂ := .inl i) h)
        · exact hne (Sum.inr_injective (hpq (a₁ := .inr a) (a₂ := .inr i) h)).symm
      have hY : ∀ i ∈ s, Disjoint Y (X i) := fun i hi => disjoint_left.2 fun y hy hyX =>
        hend i hi y (h7 ⟨hy, .inr (mem_iUnion.2 ⟨⟨i, hi⟩, hyX⟩)⟩) hyX
      have hne : ∀ i ∈ s, update X a Y i = X i ∧ update u a v i = u i := fun i hi =>
        ⟨update_of_ne (ne_of_mem_of_not_mem hi ha) Y X,
          update_of_ne (ne_of_mem_of_not_mem hi ha) v u⟩
      refine ⟨update X a Y, update u a v, fun i hi => ?_, fun i hi j hj hij => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [update_self, update_self]
          exact ⟨h1, h2, h3, h4, h5, h6, fun x hx => h7 ⟨hx.1, .inl hx.2⟩, h8⟩
        · rw [(hne i hi).1, (hne i hi).2]
          exact hX i hi
      · rcases Finset.mem_insert.1 hi with rfl | hi' <;>
          rcases Finset.mem_insert.1 hj with rfl | hj'
        · exact (hij rfl).elim
        · rw [update_self, (hne j hj').1]
          exact hY j hj'
        · rw [update_self, (hne i hi').1]
          exact (hY i hi').symm
        · rw [(hne i hi').1, (hne j hj').1]
          exact hXd i hi' j hj' hij
  obtain ⟨X, u, hX, hXd⟩ := key Finset.univ
  refine ⟨X, u, fun i => ?_, fun i j hij => hXd i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩
  obtain ⟨h1, h2, -, h4, h5, h6, h7, h8⟩ := hX i (Finset.mem_univ i)
  exact ⟨h1, h2, h4, h5, h6, fun x hx => h7 ⟨hx.1, .inl hx.2⟩, h8⟩

/-- A homotopy of a map on a set over a path, from a homotopy of the image of the path. -/
theorem exists_homotopy_of_chain {D : Set (N.carrier × N.carrier)}
    {σ : unitInterval × (N.carrier × N.carrier) → N.carrier} (hσ : ContinuousOn σ (univ ×ˢ D))
    (h0 : ∀ p ∈ D, σ (0, p) = p.1) (h1 : ∀ p ∈ D, σ (1, p) = p.2) (hd : ∀ t y, σ (t, (y, y)) = y)
    {f : C(M.carrier, N.carrier)} {c : C(unitInterval, N.carrier)}
    {h : C(unitInterval × unitInterval, N.carrier)} (hc : ∀ s, h (0, s) = c s) {X : Set M.carrier}
    {u : M.carrier → unitInterval} (hu : ContinuousOn u X) (hD : ∀ x ∈ X, (f x, c (u x)) ∈ D)
    {B : Set N.carrier} (hB : ∀ t, ∀ x ∈ X, σ (t, (f x, c (u x))) ∈ B) (hhB : ∀ p, h p ∈ B) :
    ∃ H : unitInterval × M.carrier → N.carrier, ContinuousOn H (univ ×ˢ X) ∧
      (∀ x ∈ X, H (0, x) = f x) ∧ (∀ x ∈ X, H (1, x) = h (1, u x)) ∧ (∀ t, ∀ x ∈ X, H (t, x) ∈ B) ∧
      ∀ x ∈ X, f x = c (u x) → (∀ t, h (t, u x) = f x) → ∀ t, H (t, x) = f x := by
  classical
  have hu' : Continuous fun x : X => u x := continuousOn_iff_continuous_domRestrict.1 hu
  let F₁ : (f.restrict X).Homotopy ⟨fun x : X => c (u x), c.continuous.comp hu'⟩ :=
    ⟨⟨fun p => σ (p.1, (f p.2, c (u p.2))), hσ.comp_continuous (continuous_fst.prodMk
      ((f.continuous.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        (c.continuous.comp (hu'.comp continuous_snd)))) fun p => ⟨trivial, hD _ p.2.2⟩⟩,
      fun x => h0 _ (hD _ x.2), fun x => h1 _ (hD _ x.2)⟩
  let F₂ : ContinuousMap.Homotopy (⟨fun x : X => c (u x), c.continuous.comp hu'⟩ : C(X, N.carrier))
      ⟨fun x : X => h (1, u x), h.continuous.comp (continuous_const.prodMk hu')⟩ :=
    ⟨⟨fun p => h (p.1, u p.2), h.continuous.comp (continuous_fst.prodMk (hu'.comp continuous_snd))⟩,
      fun x => hc _, fun x => rfl⟩
  let F := F₁.trans F₂
  let H : unitInterval × M.carrier → N.carrier := fun p =>
    if hp : p.2 ∈ X then F (p.1, ⟨p.2, hp⟩) else f p.2
  have hH : ∀ t, ∀ x (hx : x ∈ X), H (t, x) = F (t, ⟨x, hx⟩) := fun t x hx => dif_pos hx
  have hF : ∀ (P : N.carrier → Prop) (x : X), (∀ t, P (F₁ (t, x))) → (∀ t, P (F₂ (t, x))) →
      ∀ t, P (F (t, x)) := fun P x hP₁ hP₂ t => by
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [hP₁ _, hP₂ _]
  refine ⟨H, ?_, fun x hx => (hH 0 x hx).trans (F.apply_zero _),
    fun x hx => (hH 1 x hx).trans (F.apply_one _), fun t x hx => ?_, fun x hx hfx hhx t => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (F.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p : (univ ×ˢ X : Set _) =>
        p.2.2))).congr fun p => (hH _ _ p.2.2).symm
  · rw [hH t x hx]
    exact hF (· ∈ B) ⟨x, hx⟩ (fun t => hB t x hx) (fun t => hhB _) t
  · rw [hH t x hx]
    refine hF (· = f x) ⟨x, hx⟩ (fun t => ?_) (fun t => hhx t) t
    show σ (t, (f x, c (u x))) = f x
    rw [← hfx, hd]

/-- The pairs of points with a short path in an open set form an open set. -/
theorem isOpen_setOf_shortPath {D : Set (N.carrier × N.carrier)} (hD : IsOpen D)
    {σ : unitInterval × (N.carrier × N.carrier) → N.carrier} (hσ : ContinuousOn σ (univ ×ˢ D))
    {U : Set N.carrier} (hU : IsOpen U) : IsOpen {p | p ∈ D ∧ ∀ t, σ (t, p) ∈ U} := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := p)
    (P := fun q t => σ (t, q) ∈ U) fun t _ => by
      have h1 : ContinuousAt σ (t, p) :=
        hσ.continuousAt (prod_mem_nhds Filter.univ_mem (hD.mem_nhds hp.1))
      exact (ContinuousAt.comp (f := Prod.swap) (x := (p, t)) h1
        continuous_swap.continuousAt).eventually_mem (hU.mem_nhds (hp.2 t))
  filter_upwards [hD.mem_nhds hp.1, h] with q hq h1
  exact ⟨hq, fun t => h1 t (mem_univ t)⟩

/-- **Joins.**  The images of finitely many paths `γ i` are deformed with fixed ends, off the closed
set `K`, to paths in the open sets `Ω i`.  The map is homotopic to one with the same part over `K`
for which the ends of each path lie in a connected set that is mapped into `Ω i`.  On a thin set `Z`
the homotopy satisfies a given open condition. -/
theorem exists_joins {ι : Type*} [Finite ι] (f : C(M.carrier, N.carrier)) {K : Set N.carrier}
    (hK : IsClosed K) {V : ι → Set M.carrier} {B Ω : ι → Set N.carrier} (hV : ∀ i, IsOpen (V i))
    (hB : ∀ i, IsOpen (B i)) (hVB : ∀ i, MapsTo f (V i) (B i)) {p q : ι → M.carrier}
    (hpq : Injective (Sum.elim p q)) (γ : ∀ i, Path (p i) (q i))
    (hγ : ∀ i t, γ i t ∈ V i \ f ⁻¹' K) (h : ι → C(unitInterval × unitInterval, N.carrier))
    (h0 : ∀ i s, h i (0, s) = f (γ i s)) (hp : ∀ i t, h i (t, 0) = f (p i))
    (hq : ∀ i t, h i (t, 1) = f (q i)) (hhB : ∀ i x, h i x ∈ B i \ K)
    (h1 : ∀ i s, h i (1, s) ∈ Ω i) {Z : Set M.carrier} (hZ : IsThin (𝓡∂ 4) Z) (hZc : IsClosed Z)
    {Q : Set (M.carrier × N.carrier)} (hQ : IsOpen Q) (hfQ : ∀ x ∈ Z, (x, f x) ∈ Q) :
    ∃ (g : C(M.carrier, N.carrier)) (F : f.Homotopy g),
      (∀ t x, F (t, x) = f x ∨ ∃ i, x ∈ V i ∧ F (t, x) ∈ B i) ∧
      (∀ x, f x ∈ K ∨ g x ∈ K → g =ᶠ[𝓝 x] f) ∧ (∀ t, ∀ x ∈ Z, (x, F (t, x)) ∈ Q) ∧
      ∀ i, ∃ X, IsPreconnected X ∧ p i ∈ X ∧ q i ∈ X ∧ MapsTo g X (Ω i) := by
  classical
  obtain ⟨D, σ, hD, hd, hσ, hσ0, hσ1, hdiag⟩ := exists_shortPath N
  -- the pairs of points whose images are joined by a short path
  let O : ι → Set (M.carrier × M.carrier) := fun i =>
    {x | (f x.1, f x.2) ∈ D ∧ ∀ t, σ (t, (f x.1, f x.2)) ∈ B i \ K}
  have hBK : ∀ i, IsOpen (B i \ K) := fun i => (hB i).sdiff hK
  have hO : ∀ i, IsOpen (O i) := fun i => (isOpen_setOf_shortPath hD hσ (hBK i)).preimage
    (f := fun x : M.carrier × M.carrier => (f x.1, f x.2)) (by fun_prop)
  obtain ⟨X, u, hX, hXd⟩ := exists_thin_chains (fun i => (hV i).sdiff (hK.preimage f.continuous))
    hpq γ hγ hZ hO fun i x hx => ⟨hd _, fun t => by
      rw [hdiag]
      exact ⟨hVB i hx.1, hx.2⟩⟩
  have hH := fun i => exists_homotopy_of_chain hσ hσ0 hσ1 hdiag (f := f) (h := h i)
    (c := f.comp (γ i).toContinuousMap) (h0 i) (hX i).2.2.2.2.2.2.1
    (fun x hx => ((hX i).2.2.2.2.2.2.2.2.2 x hx).1)
    (fun t x hx => ((hX i).2.2.2.2.2.2.2.2.2 x hx).2 t) (hhB i)
  choose H hHc hH0 hH1 hHB hHe using hH
  have hXc : ∀ i, IsClosed (X i) := fun i => (hX i).1.isClosed
  have hXR : ∀ i, X i ⊆ V i \ f ⁻¹' K := fun i => (hX i).2.2.2.2.1
  have hA : IsClosed (⋃ i, X i) := isClosed_iUnion_of_finite hXc
  -- the homotopies together
  let G : unitInterval × M.carrier → N.carrier := fun y =>
    if hy : ∃ i, y.2 ∈ X i then H hy.choose y else f y.2
  have hG : ∀ i t, ∀ x ∈ X i, G (t, x) = H i (t, x) := fun i t x hx => by
    have hy : ∃ i, x ∈ X i := ⟨i, hx⟩
    have h2 : hy.choose = i := by_contra fun h2 => disjoint_left.1 (hXd h2) hy.choose_spec hx
    exact (dif_pos hy).trans (by rw [h2])
  have hGc : ContinuousOn G (univ ×ˢ ⋃ i, X i) := by
    rw [prod_iUnion]
    exact (locallyFinite_of_finite _).continuousOn_iUnion (fun i => isClosed_univ.prod (hXc i))
      fun i => (hHc i).congr fun y hy => hG i y.1 y.2 hy.2
  obtain ⟨W, hW, hAW, hWK⟩ := normal_exists_closure_subset hA
    (hK.preimage f.continuous).isOpen_compl (iUnion_subset fun i x hx => (hXR i hx).2)
  let P : Set (M.carrier × N.carrier) := (W ×ˢ univ ∩ ⋃ i, V i ×ˢ (B i \ K)) ∩ (Zᶜ ×ˢ univ ∪ Q)
  have hP : IsOpen P := ((hW.prod isOpen_univ).inter
    (isOpen_iUnion fun i => (hV i).prod (hBK i))).inter
      ((hZc.isOpen_compl.prod isOpen_univ).union hQ)
  obtain ⟨g, F, hFA, hF⟩ := exists_extend_homotopy f hA hGc (fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact (hG i 0 x hi).trans (hH0 i x hi)) hP fun t x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [hG i t x hi]
      refine ⟨⟨⟨hAW hx, trivial⟩, mem_iUnion.2 ⟨i, (hXR i hi).1, hHB i t x hi⟩⟩, ?_⟩
      by_cases hxZ : x ∈ Z
      · refine .inr ?_
        have hx' : H i (t, x) = f x := by
          rcases (hX i).2.2.2.2.2.1 ⟨hi, hxZ⟩ with rfl | rfl
          · refine hHe i _ hi ?_ (fun t => ?_) t <;> rw [(hX i).2.2.2.2.2.2.2.1]
            · exact congrArg f (γ i).source.symm
            · exact hp i t
          · refine hHe i _ hi ?_ (fun t => ?_) t <;> rw [(hX i).2.2.2.2.2.2.2.2.1]
            · exact congrArg f (γ i).target.symm
            · exact hq i t
        rw [hx']
        exact hfQ x hxZ
      · exact .inl ⟨hxZ, trivial⟩
  refine ⟨g, F, fun t x => (hF t x).imp_right fun h2 => ?_, fun x hx => ?_, fun t x hx => ?_,
    fun i => ⟨X i, (hX i).2.1, (hX i).2.2.1, (hX i).2.2.2.1, fun x hx => ?_⟩⟩
  · obtain ⟨i, h3⟩ := mem_iUnion.1 h2.1.2
    exact ⟨i, h3.1, h3.2.1⟩
  · have hxK : f x ∈ K := hx.elim id fun h2 => by
      rcases hF 1 x with h3 | h3
      · rwa [← F.apply_one x, h3] at h2
      · obtain ⟨i, h4⟩ := mem_iUnion.1 h3.1.2
        exact absurd (F.apply_one x ▸ h2) h4.2.2
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h2 => hWK h2 hxK] with y hy
    exact (F.apply_one y).symm.trans
      ((hF 1 y).resolve_right fun h2 => hy (subset_closure h2.1.1.1))
  · rcases hF t x with h2 | h2
    · rw [h2]
      exact hfQ x hx
    · exact h2.2.resolve_left fun h3 => h3.1 hx
  · rw [← F.apply_one x, hFA 1 x (mem_iUnion.2 ⟨i, hx⟩), hG i 1 x hx, hH1 i x hx]
    exact h1 i _

end HandleCalculus.Gompf
