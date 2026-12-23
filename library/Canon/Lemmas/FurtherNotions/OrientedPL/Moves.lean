/-
Stellar moves give orientation-preserving piecewise linear homeomorphisms.
-/
import Canon.Lemmas.FurtherNotions.OrientedPL.Composition
import Canon.Lemmas.SimplicialComplex.BistellarPL
import Canon.Lemmas.SimplicialComplex.PLHomeomorphic

/-!
# Stellar moves as orientation-preserving piecewise linear homeomorphisms

Renaming the vertices, and sending the new vertex of a stellar subdivision to the barycentre of
the subdivided simplex, are linear on the realisations.  A linear map preserves the orientations
when its matrix in positive orderings of two tetrahedra has non-negative determinant.

## Main results

* `FurtherNotions.OrientedPL.exists_isOrientationPreserving`: two oriented singular 3-manifolds that
  are joined by stellar moves have an orientation-preserving piecewise linear homeomorphism.
-/

open Geometry.SimplicialComplex Matrix PreAbstractSimplicialComplex

noncomputable section

namespace FurtherNotions.OrientedPL

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {K : PreAbstractSimplicialComplex V}
  {L : PreAbstractSimplicialComplex W} {P : Set (Fin 4 → V)} {Q : Set (Fin 4 → W)}

/-- A piecewise linear homeomorphism that is linear, with vertices `x` sent to `φ x`, preserves the
orientations if `φ` has a non-negative determinant in positive orderings of any two tetrahedra of
which the first is carried into the second. -/
theorem isOrientationPreserving_of_linear {e : PLEquiv K.realization L.realization}
    (hP : K.IsOrientation P) {φ : V → W →₀ ℝ}
    (he : ∀ x, (e.toEquiv x : W →₀ ℝ) = Finsupp.linearCombination ℝ φ (x : V →₀ ℝ))
    (h : ∀ v ∈ P, ∀ w ∈ Q, (∀ i, ∀ y ∉ Set.range w, φ (v i) y = 0) →
      0 ≤ (Matrix.of fun i j => φ (v i) (w j)).det) : IsOrientationPreserving e P Q := by
  intro v hv w hw p hp hpw _
  by_cases hdet : (Matrix.of fun i j => (p i : V →₀ ℝ) (v j)).det = 0
  · simp [hdet]
  have hval : ∀ i y, (e.toEquiv (p i) : W →₀ ℝ) y = ∑ j, (p i : V →₀ ℝ) (v j) * φ (v j) y :=
    fun i y => by
      rw [he, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (s := Finset.univ.image v) (fun x hx => by_contra fun h => Finsupp.mem_support_iff.1 hx
          (hp i x fun h' => h (by simpa using h'))) _ (by simp),
        Finset.sum_image (hP.1 v hv).1.injOn]
      simp
  have hφ : ∀ j, ∀ y ∉ Set.range w, φ (v j) y = 0 := fun j y hy =>
    congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet (v := fun j => φ (v j) y)
      (funext fun i => by simpa [Matrix.mulVec, dotProduct, hval] using hpw i y hy)) j
  have hmul : (Matrix.of fun i j => (e.toEquiv (p i) : W →₀ ℝ) (w j)) =
      (Matrix.of fun i j => (p i : V →₀ ℝ) (v j)) * Matrix.of fun i j => φ (v i) (w j) := by
    ext i j
    simp [hval, Matrix.mul_apply]
  rw [hmul, Matrix.det_mul, ← mul_assoc]
  exact mul_nonneg (mul_self_nonneg _) (h v hv w hw hφ)

/-- Two positive orderings of one tetrahedron give the same determinants. -/
theorem det_eq_of_mem (hP : K.IsOrientation P) {v w : Fin 4 → V} (hv : v ∈ P) (hw : w ∈ P)
    (h : ∀ i, v i ∈ Set.range w) (B : Fin 4 → V → ℝ) :
    (Matrix.of fun i j => B i (w j)).det = (Matrix.of fun i j => B i (v j)).det := by
  choose π hπ using h
  have hinj : Function.Injective π := fun i j hij => (hP.1 v hv).1 (by rw [← hπ, ← hπ, hij])
  let σ := Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj)
  have hσ : w ∘ σ = v := funext hπ
  have hsign : Equiv.Perm.sign σ = 1 :=
    ((hP.2.1 w (hP.1 w hw).1 (hP.1 w hw).2 σ).1 (hσ ▸ hv)).1 hw
  have hdet := Matrix.det_permute' σ (Matrix.of fun i j => B i (w j))
  rw [hsign, Units.val_one, Int.cast_one, one_mul] at hdet
  rw [← hdet, ← hσ]
  rfl

/-- Renaming the vertices is an orientation-preserving piecewise linear homeomorphism. -/
theorem exists_isOrientationPreserving_map (hP : K.IsOrientation P) {f : V → W}
    (hf : Set.InjOn f K.vertices) :
    ∃ e : PLEquiv K.realization (K.map f).realization,
      IsOrientationPreserving e P ((fun v => f ∘ v) '' P) := by
  have hfin : K.faces.Finite := hP.2.2.2.1
  refine ⟨PLEquiv.ofLinearBijOn (finite_faces_realisation hfin)
    (finite_faces_realisation (hfin.image _)) _
    (bijOn_linearCombination_space K (fun i => Finsupp.single (f i) 1) (K.map f).realization
      (fun i hi j hj h => hf hi hj (Finsupp.single_left_injective one_ne_zero h)) ?_),
    isOrientationPreserving_of_linear hP (fun _ => rfl) ?_⟩
  · show (fun s : Finset W => s.image _) '' ((fun s : Finset V => s.image f) '' K.faces) = _
    simp only [Set.image_image, Finset.image_image, Function.comp_def]
  · rintro v hv - ⟨w, hw, rfl⟩ h
    have hvert : ∀ u ∈ P, ∀ i, u i ∈ K.vertices := fun u hu i =>
      subset_vertices_of_mem (hP.1 u hu).2
        (Finset.mem_coe.2 (Finset.mem_image_of_mem u (Finset.mem_univ i)))
    have hmem : ∀ i, v i ∈ Set.range w := fun i => by
      obtain ⟨j, hj⟩ := by_contra fun hi => one_ne_zero (α := ℝ) (by simpa using h i (f (v i)) hi)
      exact ⟨j, hf (hvert w hw j) (hvert v hv i) hj⟩
    have hone : (Matrix.of fun i j => Finsupp.single (f (v i)) (1 : ℝ) (f (v j))) = 1 := by
      ext i j
      rw [Matrix.of_apply, Finsupp.single_apply, Matrix.one_apply]
      exact if_congr ⟨fun h => (hP.1 v hv).1 (hf (hvert v hv i) (hvert v hv j) h),
        fun h => h ▸ rfl⟩ rfl rfl
    have hdet := det_eq_of_mem hP hv hw hmem fun i x => Finsupp.single (f (v i)) (1 : ℝ) (f x)
    rw [hone, Matrix.det_one] at hdet
    exact hdet.symm ▸ zero_le_one

/-- The barycentre of a set of vertices. -/
def barycentre (s : Finset V) : V →₀ ℝ :=
  ∑ i ∈ s, (s.card : ℝ)⁻¹ • Finsupp.single i (1 : ℝ)

theorem barycentre_apply (s : Finset V) (x : V) :
    barycentre s x = if x ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  simp [barycentre, Finsupp.single_apply]

/-- The linear map that keeps the vertices of a complex and sends the new vertex of a stellar
subdivision to the barycentre of the subdivided simplex carries the one polyhedron onto the
other. -/
theorem bijOn_stellarSubdivisionB {s : Finset V} (hs : s ∈ K.faces) {a : V}
    (ha : a ∉ K.vertices) :
    Set.BijOn (Finsupp.linearCombination ℝ
        (Function.update (fun x => Finsupp.single x (1 : ℝ)) a (barycentre s)))
      (K.stellarSubdivisionB s a).realization.space K.realization.space := by
  let S := (K.map some).stellarSubdivision (s.image some) none
  let g : Option V → V := fun o => o.getD a
  have hgsome : ∀ t : Finset V, (t.image some).image g = t := fun t => by
    rw [Finset.image_image]
    exact Finset.image_id
  have hsub : ∀ t : Finset V, s.image some ⊆ t.image some ↔ s ⊆ t := fun t =>
    Finset.image_subset_image_iff (Option.some_injective V)
  have hfaces : (K.stellarSubdivisionB s a).faces = (fun t => t.image g) '' S.faces := by
    ext t
    constructor
    · rintro (⟨ht, hst⟩ | ⟨hat, hst, ht⟩)
      · exact ⟨t.image some, Or.inl ⟨⟨t, ht, rfl⟩, mt (hsub t).1 hst⟩, hgsome t⟩
      · refine ⟨insert none ((t.erase a).image some), Or.inr ⟨(t.erase a).image some,
          ⟨⟨t.erase a ∪ s, ht, ?_⟩, mt (hsub _).1 hst⟩, rfl⟩, ?_⟩
        · exact (Finset.image_union _ _).trans (Finset.union_comm _ _)
        · show (insert none ((t.erase a).image some)).image g = t
          rw [Finset.image_insert, hgsome]
          exact Finset.insert_erase hat
    · rintro ⟨_, ⟨⟨t, ht, rfl⟩, hst⟩ | ⟨u, ⟨⟨t, ht, htu⟩, hsu⟩, rfl⟩, rfl⟩
      · show (t.image some).image g ∈ _
        rw [hgsome]
        exact Or.inl ⟨ht, mt (hsub t).2 hst⟩
      · obtain ⟨v, hvt, rfl⟩ := Finset.subset_image_iff.1
          (Finset.subset_union_right.trans htu.symm.subset)
        have hav : a ∉ v := fun h => notMem_of_notMem_vertices ha ht (hvt h)
        have hts : v ∪ s = t := Finset.image_injective (Option.some_injective V) (by
          rw [Finset.image_union, Finset.union_comm]; exact htu.symm)
        show (insert none (v.image some)).image g ∈ _
        rw [Finset.image_insert, hgsome]
        refine Or.inr ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
        · rw [show g none = a from rfl, Finset.erase_insert hav]
          exact mt (hsub v).2 hsu
        · rw [show g none = a from rfl, Finset.erase_insert hav, hts]
          exact ht
  have hvert : ∀ t ∈ S.faces, some a ∉ t := by
    rintro _ (⟨⟨t, ht, rfl⟩, -⟩ | ⟨u, ⟨⟨t, ht, htu⟩, -⟩, rfl⟩) h
    · exact notMem_of_notMem_vertices ha ht (by simpa using h)
    · have hu : some a ∈ u := by simpa using h
      have := htu.symm.subset (Finset.mem_union_right _ hu)
      exact notMem_of_notMem_vertices ha ht (by simpa using this)
  have hψ := bijOn_linearCombination_space S (fun o => Finsupp.single (g o) (1 : ℝ))
    (K.stellarSubdivisionB s a).realization (by
      intro o ho o' ho' h
      have h' : g o = g o' := Finsupp.single_left_injective one_ne_zero h
      have ho1 : o ≠ some a := fun h => hvert _ ho (h ▸ Finset.mem_singleton_self o)
      have ho2 : o' ≠ some a := fun h => hvert _ ho' (h ▸ Finset.mem_singleton_self o')
      rcases o with _ | x <;> rcases o' with _ | y
      · rfl
      · exact absurd (congrArg some h'.symm) ho2
      · exact absurd (congrArg some h') ho1
      · exact congrArg some h') (by
      show (fun t : Finset V => t.image _) '' _ = _
      rw [hfaces, Set.image_image]
      simp only [Finset.image_image, Function.comp_def])
  have hχ := bijOn_stellarSubdivision hs
  have hcomp : ∀ x ∈ (onFinsupp (𝕜 := ℝ) S).space, Finsupp.linearCombination ℝ
      (Function.update (fun x => Finsupp.single x (1 : ℝ)) a (barycentre s))
      (Finsupp.linearCombination ℝ (fun o => Finsupp.single (g o) (1 : ℝ)) x) =
      Finsupp.linearCombination ℝ (fun o : Option V => o.elim (barycentre s)
        (Finsupp.single · 1)) x := fun x hx => by
    obtain ⟨t, ht, -, -, h0⟩ := (mem_space_onFinsupp _ _).1 hx
    rw [Finsupp.linearCombination_apply _ x, Finsupp.linearCombination_apply _ x, map_finsuppSum]
    refine Finsupp.sum_congr fun o ho => ?_
    have hoa : o ≠ some a := fun h => hvert t ht (h ▸ by_contra fun h' =>
      Finsupp.mem_support_iff.1 ho (h0 o h'))
    rw [map_smul, Finsupp.linearCombination_single, one_smul]
    rcases o with _ | y
    · rw [show g none = a from rfl, Function.update_self]
      rfl
    · rw [show g (some y) = y from rfl, Function.update_of_ne fun h => hoa (congrArg some h)]
      rfl
  refine ⟨fun y hy => ?_, fun y hy y' hy' h => ?_, fun z hz => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hψ.surjOn hy
    exact (hcomp x hx).symm ▸ hχ.mapsTo hx
  · obtain ⟨x, hx, rfl⟩ := hψ.surjOn hy
    obtain ⟨x', hx', rfl⟩ := hψ.surjOn hy'
    rw [hcomp x hx, hcomp x' hx'] at h
    rw [hχ.injOn hx hx' h]
  · obtain ⟨x, hx, rfl⟩ := hχ.surjOn hz
    exact ⟨_, hψ.mapsTo hx, hcomp x hx⟩

/-- A stellar subdivision of an oriented complex has an orientation-preserving piecewise linear
homeomorphism onto the complex. -/
theorem exists_isOrientationPreserving_stellarSubdivisionB (hP : K.IsOrientation P)
    {s : Finset V} (hs : s ∈ K.faces) {a : V} (ha : a ∉ K.vertices)
    (hP' : (K.stellarSubdivisionB s a).IsOrientation (stellarOrientation P s a)) :
    ∃ e : PLEquiv (K.stellarSubdivisionB s a).realization K.realization,
      IsOrientationPreserving e (stellarOrientation P s a) P := by
  refine ⟨PLEquiv.ofLinearBijOn (finite_faces_realisation hP'.2.2.2.1)
    (finite_faces_realisation hP.2.2.2.1) _ (bijOn_stellarSubdivisionB hs ha),
    isOrientationPreserving_of_linear hP' (fun _ => rfl) ?_⟩
  have hne : ∀ u ∈ P, ∀ i, u i ≠ a := fun u hu i h =>
    notMem_of_notMem_vertices ha (hP.1 u hu).2
      (h ▸ Finset.mem_image_of_mem u (Finset.mem_univ i))
  have hone : ∀ u ∈ P, (Matrix.of fun i j => Finsupp.single (u i) (1 : ℝ) (u j)) = 1 :=
    fun u hu => by
      ext i j
      rw [Matrix.of_apply, Finsupp.single_apply, Matrix.one_apply]
      exact if_congr (hP.1 u hu).1.eq_iff rfl rfl
  rintro u (⟨hu, -⟩ | ⟨v, hv, i, -, hi, rfl⟩) w hw h
  · have hφ : ∀ k, Function.update (fun x => Finsupp.single x (1 : ℝ)) a (barycentre s) (u k) =
        Finsupp.single (u k) 1 := fun k => Function.update_of_ne (hne u hu k) _ _
    simp only [hφ] at h ⊢
    have hmem : ∀ k, u k ∈ Set.range w := fun k =>
      by_contra fun hk => one_ne_zero (α := ℝ) (by simpa using h k (u k) hk)
    rw [det_eq_of_mem hP hu hw hmem fun k x => Finsupp.single (u k) (1 : ℝ) x, hone u hu,
      Matrix.det_one]
    exact zero_le_one
  · have hφ : ∀ k, Function.update (fun x => Finsupp.single x (1 : ℝ)) a (barycentre s)
        (Function.update v i a k) =
          Function.update (fun k => Finsupp.single (v k) (1 : ℝ)) i (barycentre s) k := fun k => by
      rcases eq_or_ne k i with rfl | hk
      · simp
      · rw [Function.update_of_ne hk, Function.update_of_ne hk,
          Function.update_of_ne (hne v hv k)]
    simp only [hφ] at h ⊢
    have hcard : (s.card : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hi))
    have hmem : ∀ k, v k ∈ Set.range w := fun k => by_contra fun hk => by
      have h' := h k (v k) hk
      rcases eq_or_ne k i with rfl | hki
      · rw [Function.update_self, barycentre_apply, if_pos hi] at h'
        exact hcard h'
      · rw [Function.update_of_ne hki, Finsupp.single_eq_same] at h'
        exact one_ne_zero h'
    rw [det_eq_of_mem hP hv hw hmem fun k x =>
      Function.update (fun k => Finsupp.single (v k) (1 : ℝ)) i (barycentre s) k x]
    have hrow : (Matrix.of fun k j =>
        Function.update (fun k => Finsupp.single (v k) (1 : ℝ)) i (barycentre s) k (v j)) =
        (1 : Matrix (Fin 4) (Fin 4) ℝ).updateRow i fun j => barycentre s (v j) := by
      rw [← hone v hv]
      ext k j
      rcases eq_or_ne k i with rfl | hk
      · simp
      · simp [hk]
    rw [hrow, ← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]
    show 0 ≤ barycentre s (v i)
    rw [barycentre_apply, if_pos hi]
    positivity

/-- A stellar move from an oriented singular 3-manifold gives an orientation-preserving piecewise
linear homeomorphism. -/
theorem exists_isOrientationPreserving_of_isStellarMoveB
    {X Y : PreAbstractSimplicialComplex V × Set (Fin 4 → V)} (h : IsStellarMoveB X Y)
    (hX : X.1.IsSingularManifold) :
    ∃ e : PLEquiv X.1.realization Y.1.realization, IsOrientationPreserving e X.2 Y.2 := by
  have hY := h.isOrientation_right hX
  obtain ⟨hXo, ⟨s, hs, a, ha, rfl⟩ | ⟨f, hf, rfl⟩⟩ := h
  · obtain ⟨e, he⟩ := exists_isOrientationPreserving_stellarSubdivisionB hXo hs ha hY
    exact ⟨e.symm, he.symm hXo⟩
  · exact exists_isOrientationPreserving_map hXo hf

/-- Two oriented singular 3-manifolds that are joined by stellar moves have an
orientation-preserving piecewise linear homeomorphism. -/
theorem exists_isOrientationPreserving (hK : K.IsSingularManifold)
    (h : IsPLInvariant.OrientedPLHomeomorphic K P L Q) :
    ∃ e : PLEquiv K.realization L.realization, IsOrientationPreserving e P Q := by
  obtain ⟨hP, hQ, f, g, hf, hg, hc⟩ := h
  have key := eqvGen_isStellarMove_eq_of_isStellarMove
    (C := fun X : PreAbstractSimplicialComplex ℕ × Set (Fin 4 → ℕ) =>
      ∃ e : PLEquiv K.realization X.1.realization, IsOrientationPreserving e P X.2)
    (fun X Y hXY hX => propext (by
      obtain ⟨e', he'⟩ := exists_isOrientationPreserving_of_isStellarMoveB hXY hX
      have hY := hXY.isOrientation_right hX
      exact ⟨fun ⟨e, he⟩ => ⟨e.trans e', he.trans hP hXY.1 he'⟩,
        fun ⟨e, he⟩ => ⟨e.trans e'.symm, he.trans hP hY (he'.symm hY)⟩⟩))
    hc (hK.map_of_injOn hf) (hP.map_of_injOn hf)
  obtain ⟨e, he⟩ := key.mp (exists_isOrientationPreserving_map hP hf)
  obtain ⟨e', he'⟩ := exists_isOrientationPreserving_map hQ hg
  have hQ' := hQ.map_of_injOn hg
  exact ⟨e.trans e'.symm, he.trans hP hQ' (he'.symm hQ')⟩

end FurtherNotions.OrientedPL

end
