/-
Equations of the links of a cube with a given one off the balls.
-/
import Canon.Lemmas.Manifold.EquationSystem.TwoSystems
import Canon.Lemmas.FurtherNotions.KirbySlide.ImplantedIsotopy
import Canon.Lemmas.FurtherProofs.SingularCube.CubeEquations

/-!
# Equations of the links of a cube with a given one off the balls

The links of a cube have equations which agree off the balls. There they may be a given equation of
one of the links, if the balls are moved by an isotopy. It keeps the points of the links and those
of smaller balls. First it moves the points of shells in which the links are rays, then those
outside.

## Main result

* `FurtherProofs.SingularCube.IsSaddleCube.exists_isotopy_cubeEquations`
-/

open InstantonFloer.CubeExample Manifold Metric Set
open scoped ContDiff Manifold

namespace FurtherProofs.SingularCube

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {S U V : Set M} {f g : M → ℂ}

/-- Two equations of one submanifold which agree where their domains meet give one equation near a
closed set. -/
private theorem exists_joinedEquation (hf : IsEquation I S f) (hg : IsEquation I S g)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : ∀ x ∈ U ∩ V, IsConformalAt I g f x) {C : Set M}
    (hC : IsClosed C) (hCU : C ⊆ U ∪ V) : ∃ e, IsEquation I S e ∧
      (∀ x ∈ U ∩ C, IsConformalAt I e f x) ∧ ∀ x ∈ V ∩ C, IsConformalAt I e g x := by
  obtain ⟨e, he, h⟩ := hf.exists_isConformalAt hC ((hf.isEquationSystem (ι := Unit)
    fun _ => hU).sumElim (hg.isEquationSystem (ι := Unit) fun _ => hV)
      fun _ _ x hx hx' => hUV x ⟨hx, hx'⟩) fun x hx => (hCU hx.2).elim
        (fun h => mem_iUnion.2 ⟨.inl (), h⟩) fun h => mem_iUnion.2 ⟨.inr (), h⟩
  exact ⟨e, he, h (.inl ()), h (.inr ())⟩

/-- Two equations of one submanifold which agree on an open set differ by an isotopy. -/
private theorem exists_equationIsotopy (hf : IsEquation I S f) (hg : IsEquation I S g)
    (hU : IsOpen U) (h : ∀ x ∈ U, IsConformalAt I g f x) {K O : Set M} (hK : IsCompact K)
    (hO : IsOpen O) (hOK : O ⊆ K) (hOU : Oᶜ ⊆ U) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, IsCompactlySupportedIsotopy I ψ ∧
      (∀ t x, x ∉ K ∨ x ∈ S → ψ t x = x) ∧ ∀ x, IsConformalAt I (g ∘ ψ 1) f x := by
  obtain ⟨ψ, h1, h2, h3⟩ := (hf.isEquationSystem (ι := Unit)
    fun _ => isOpen_univ).exists_isotopy_of_isOpen (hg.isEquationSystem (ι := Unit)
      fun _ => isOpen_univ) hf.isClosed (fun _ _ => mem_iUnion.2 ⟨(), trivial⟩)
        (fun _ _ => mem_iUnion.2 ⟨(), trivial⟩) hU hK
          (fun x hx => hOU fun hxO => hx.2 (interior_maximal hOK hO hxO)) fun _ _ x hx _ _ => h x hx
  exact ⟨ψ, h1, h2, fun x => h3 () () x trivial trivial⟩

/-- Two equations which agree off an open set agree off a smaller set after an isotopy. -/
private theorem exists_isotopy_of_isConformalAt [CompactSpace M] (hf : IsEquation I S f)
    (hg : IsEquation I S g) {B D : ℕ → Set M} (hB : ∀ k, IsOpen (B k)) (hD : ∀ k, IsClosed (D k))
    (hBD : ∀ k, B k ⊆ D k) (hDB : ∀ j k, j < k → D j ⊆ B k) {O₁ O₂ : Set M} (hO₂ : IsOpen O₂)
    (hO : closure O₁ ⊆ O₂) (hDO : ∀ k, D k ⊆ O₁) (h : ∀ x ∉ O₁, IsConformalAt I g f x) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, IsCompactlySupportedIsotopy I ψ ∧
      (∀ t x, x ∉ closure O₂ ∨ x ∈ B 0 ∨ x ∈ S → ψ t x = x) ∧
        ∀ x ∉ D 8, IsConformalAt I (f ∘ ψ 1) g x := by
  -- in a shell the second equation becomes the first
  obtain ⟨e, he, heg, hef⟩ := exists_joinedEquation hg hf (U := B 2 ∪ (D 6)ᶜ) (V := B 6 \ D 2)
    ((hB _).union (hD _).isOpen_compl) ((hB _).sdiff (hD _))
    (fun x hx => (hx.1.elim (fun h1 => hx.2.2 (hBD _ h1)) fun h1 => h1 (hBD _ hx.2.1)).elim)
    (C := D 1 ∪ (B 7)ᶜ ∪ D 5 \ B 3)
    (((hD _).union (hB _).isClosed_compl).union ((hD _).sdiff (hB _))) (by
      rintro x ((hx | hx) | hx)
      · exact .inl (.inl (hDB 1 2 (by norm_num) hx))
      · exact .inl (.inr fun h1 => hx (hDB 6 7 (by norm_num) h1))
      · exact .inr ⟨hDB 5 6 (by norm_num) hx.1, fun h1 => hx.2 (hDB 2 3 (by norm_num) h1)⟩)
  obtain ⟨ψ, hψ, hψS, hψe⟩ := exists_equationIsotopy hg he (U := B 1 ∪ (D 7)ᶜ)
    ((hB _).union (hD _).isOpen_compl) (by
      rintro x (hx | hx)
      · exact heg x ⟨.inl (hDB 1 2 (by norm_num) (hBD _ hx)), .inl (.inl (hBD _ hx))⟩
      · exact heg x ⟨.inr fun h1 => hx (hBD _ (hDB 6 7 (by norm_num) h1)),
          .inl (.inr fun h1 => hx (hBD _ h1))⟩)
    (K := D 8 \ B 0) (O := B 8 \ D 0) ((hD _).sdiff (hB _)).isCompact
    ((hB _).sdiff (hD _)) (sdiff_subset_sdiff (hBD _) (hBD _)) fun x hx => by
      by_contra h1
      exact hx ⟨hDB 7 8 (by norm_num) (not_not.1 fun h2 => h1 (.inr h2)),
        fun h2 => h1 (.inl (hDB 0 1 (by norm_num) h2))⟩
  -- then outside
  obtain ⟨e', he', hee, hef'⟩ := exists_joinedEquation he hf (U := B 5) (V := (D 3)ᶜ) (hB _)
    (hD _).isOpen_compl (fun x hx => (hef x ⟨⟨hDB 5 6 (by norm_num) (hBD _ hx.1),
      fun h1 => hx.2 (hBD _ (hDB 2 3 (by norm_num) h1))⟩, .inr ⟨hBD _ hx.1,
        fun h1 => hx.2 (hBD _ h1)⟩⟩).symm) isClosed_univ fun x _ => or_iff_not_imp_right.2
          fun h1 => hDB 3 5 (by norm_num) (not_not.1 h1)
  obtain ⟨ψ', hψ', hψS', hψe'⟩ := exists_equationIsotopy he he' (U := B 5 ∪ (closure O₁)ᶜ)
    ((hB _).union isClosed_closure.isOpen_compl) (by
      rintro x (hx | hx)
      · exact hee x ⟨hx, trivial⟩
      · have h1 : x ∉ O₁ := fun h1 => hx (subset_closure h1)
        have h2 (k) : x ∉ D k := fun h2 => h1 (hDO k h2)
        exact (hef' x ⟨h2 3, trivial⟩).trans ((h x h1).symm.trans
          (heg x ⟨.inr (h2 6), .inl (.inr fun h3 => h2 7 (hBD _ h3))⟩).symm))
    (K := closure O₂ \ B 4) (O := O₂ \ D 4) (isClosed_closure.sdiff (hB _)).isCompact
    (hO₂.sdiff (hD _)) (sdiff_subset_sdiff subset_closure (hBD _)) fun x hx => by
      by_contra h1
      exact hx ⟨hO (not_not.1 fun h2 => h1 (.inr h2)),
        fun h2 => h1 (.inl (hDB 4 5 (by norm_num) h2))⟩
  refine ⟨fun t => (ψ t).trans (ψ' t), FurtherNotions.isCompactlySupportedIsotopy_trans hψ hψ',
    fun t x hx => ?_, fun x hx => ?_⟩
  · suffices h1 : ψ t x = x ∧ ψ' t x = x from (congrArg (ψ' t) h1.1).trans h1.2
    obtain hx | hx | hx := hx
    · exact ⟨hψS t x (.inl fun h1 => hx (subset_closure (hO (subset_closure (hDO 8 h1.1))))),
        hψS' t x (.inl fun h1 => hx h1.1)⟩
    · exact ⟨hψS t x (.inl fun h1 => h1.2 hx),
        hψS' t x (.inl fun h1 => h1.2 (hDB 0 4 (by norm_num) (hBD _ hx)))⟩
    · exact ⟨hψS t x (.inr hx), hψS' t x (.inr hx)⟩
  · have h1 : ψ 1 x = x := hψS 1 x (.inl fun h1 => hx h1.1)
    have h2 : ψ' 1 (ψ 1 x) ∉ D 3 := fun h2 => by
      rw [h1] at h2
      have h3 := hψS' 1 _ (.inl fun h3 => h3.2 (hDB 3 4 (by norm_num) h2))
      rw [(ψ' 1).injective h3] at h2
      exact hx (hBD _ (hDB 3 8 (by norm_num) h2))
    exact ((hef' _ ⟨h2, trivial⟩).symm.comp ((ψ' 1).contMDiff.comp (ψ 1).contMDiff)).trans
      (((hψe' _).comp (ψ 1).contMDiff).trans (hψe x))

end

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {N : ℕ} {L : (Fin N → Fin 3) → Set Y} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y}

/-- Outside smaller balls the links of a cube are the same. -/
theorem IsSaddleCube.mem_of_notMem (h : IsSaddleCube L φ) {r : ℝ} (hr : 0 < r)
    (hr2 : 7 / 8 ≤ r ^ 2) {v w : Fin N → Fin 3} {x : Y} (hx : x ∈ L v)
    (hxr : x ∉ ⋃ i, φ i '' closedBall 0 r) : x ∈ L w := by
  by_cases hx1 : x ∈ ⋃ i, φ i '' closedBall 0 1
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx1
    rw [mem_closedBall_zero_iff] at hq
    have hq' : r ≤ ‖q‖ := (not_le.1 fun h1 =>
      hxr (mem_iUnion.2 ⟨i, q, mem_closedBall_zero_iff.2 h1, rfl⟩)).le
    have h2 : 7 / 8 ≤ ‖q‖ ^ 2 := hr2.trans (pow_le_pow_left₀ hr.le hq' 2)
    have h3 (u) : φ i q ∈ L u ↔ IsRayPoint q :=
      (h.mem_iff u i (hq.trans one_le_two)).trans (turnEquation_eq_zero_iff_ray _ (x := (0, q)) h2)
    exact (h3 w).2 ((h3 v).1 hx)
  · exact (h.mem_iff_of_notMem v w hx1).1 hx

variable [IsManifold (𝓡 3) ∞ Y]

/-- A diffeomorphism which keeps the links of a cube takes equations to equations. -/
private noncomputable def CubeEquations.map {T : SaddleEquations} (Z : CubeEquations T L φ)
    (Ψ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y) (hΨ : ∀ v, Ψ.symm ⁻¹' L v = L v) :
    CubeEquations T L fun i => Ψ ∘ φ i where
  equation v := Z.equation v ∘ Ψ.symm
  isEquation v :=
    have h := (Z.isEquation v).isEquationSystem (ι := Unit) fun _ => isOpen_univ
    { contMDiff := (Z.isEquation v).contMDiff.comp Ψ.symm.contMDiff
      eq_zero_iff x := ((Z.isEquation v).eq_zero_iff _).trans (Set.ext_iff.1 (hΨ v) x)
      surjective x hx := (h.comp_isLocalDiffeomorph Ψ.symm.isLocalDiffeomorph).surjective (i := ())
        trivial ((Set.ext_iff.1 (hΨ v) x).2 hx) }
  isConformalAt_ball v i q hq := by
    have h : (Z.equation v ∘ Ψ.symm) ∘ (Ψ ∘ φ i) = Z.equation v ∘ φ i :=
      funext fun q => congrArg (Z.equation v) (Ψ.symm_apply_apply _)
    exact h ▸ Z.isConformalAt_ball v i hq
  isConformalAt v w y hy := (Z.isConformalAt v w (y := Ψ.symm y) fun h => hy (by
    obtain ⟨i, q, hq, h⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, q, hq, (congrArg Ψ h).trans (Ψ.apply_symm_apply y)⟩)).comp
      Ψ.symm.contMDiff

variable [T2Space Y] [CompactSpace Y]

/-- **Equations of the links of a cube with a given one off the balls**: the balls are moved by an
isotopy which keeps the points of the links and those of smaller balls. -/
theorem IsSaddleCube.exists_isotopy_cubeEquations (h : IsSaddleCube L φ) (T : SaddleEquations)
    {v₀ : Fin N → Fin 3} {f : Y → ℂ} (hf : IsEquation (𝓡 3) (L v₀) f) {O : Set Y} (hO : IsOpen O)
    (hφO : ∀ i, φ i '' closedBall 0 2 ⊆ O) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hr2 : 7 / 8 ≤ r ^ 2) :
    ∃ ψ : ℝ → Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y, IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ t x, (x ∉ O ∨ (∃ i, x ∈ φ i '' closedBall 0 r) ∨ ∃ v, x ∈ L v) → ψ t x = x) ∧
      ∃ Z : CubeEquations T L fun i => ψ 1 ∘ φ i,
        ∀ v, ∀ y ∉ ⋃ i, ψ 1 '' (φ i '' ball 0 1), IsConformalAt (𝓡 3) (Z.equation v) f y := by
  -- the unions of the open and of the closed balls
  let B (s : ℝ) : Set Y := ⋃ i, φ i '' ball 0 s
  let D (s : ℝ) : Set Y := ⋃ i, φ i '' closedBall 0 s
  have hB (s) : IsOpen (B s) :=
    isOpen_iUnion fun i => (h.isLocalDiffeomorph i).isOpenMap _ isOpen_ball
  have hD (s) : IsClosed (D s) := isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall 0 s).image (h.isLocalDiffeomorph i).contMDiff.continuous).isClosed
  have hBD (s) : B s ⊆ D s := iUnion_mono fun i => image_mono ball_subset_closedBall
  have hDB {s t} (hst : s < t) : D s ⊆ B t :=
    iUnion_mono fun i => image_mono (closedBall_subset_ball hst)
  obtain ⟨a, ha, har, -⟩ := exists_seq_strictMono_tendsto' hr1
  obtain ⟨O₂, hO₂, hDO₂, hO₂O⟩ := normal_exists_closure_subset (hD 2) hO (iUnion_subset hφO)
  obtain ⟨O₁, hO₁, hDO₁, hO₁O₂⟩ := normal_exists_closure_subset (hD 2) hO₂ hDO₂
  obtain ⟨Z₀, hZ₀⟩ := h.exists_cubeEquations T (hf.isEquationSystem (ι := Unit)
    fun _ => isOpen_univ) hO₁.isClosed_compl (fun i => disjoint_compl_left_iff_subset.2
      ((subset_iUnion (fun i => φ i '' closedBall 0 2) i).trans hDO₁))
        fun x _ => mem_iUnion.2 ⟨(), trivial⟩
  obtain ⟨ψ, hψ, hψS, hψf⟩ := exists_isotopy_of_isConformalAt hf (Z₀.isEquation v₀)
    (B := fun k => B (a k)) (D := fun k => D (a k)) (fun _ => hB _) (fun _ => hD _)
    (fun _ => hBD _) (fun _ _ h => hDB (ha h)) hO₂ hO₁O₂
    (fun k => ((hDB ((har k).2.trans one_lt_two)).trans (hBD _)).trans hDO₁)
    fun x hx => hZ₀ v₀ () x ⟨trivial, hx⟩
  have hfix (t x) (hx : x ∉ O ∨ (∃ i, x ∈ φ i '' closedBall 0 r) ∨ ∃ v, x ∈ L v) : ψ t x = x := by
    by_cases hxr : x ∈ D r
    · exact hψS t x (.inr (.inl (hDB (har 0).1 hxr)))
    obtain hx | hx | ⟨v, hx⟩ := hx
    · exact hψS t x (.inl fun h1 => hx (hO₂O h1))
    · exact (hxr (mem_iUnion.2 hx)).elim
    · exact hψS t x (.inr (.inr (h.mem_of_notMem hr hr2 hx hxr)))
  have hψL (v) : (ψ 1).symm ⁻¹' L v = L v := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have h1 := hfix 1 _ (.inr (.inr ⟨v, hx⟩))
      rw [Diffeomorph.apply_symm_apply] at h1
      exact h1 ▸ hx
    · rw [mem_preimage, ← hfix 1 x (.inr (.inr ⟨v, hx⟩)), Diffeomorph.symm_apply_apply]
      exact hx
  refine ⟨ψ, hψ, hfix, Z₀.map (ψ 1) hψL, fun v y hy => ?_⟩
  have hy' : (ψ 1).symm y ∉ B 1 := fun h1 => hy (by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    exact mem_iUnion.2 ⟨i, _, hi, (ψ 1).apply_symm_apply y⟩)
  have h1 := ((Z₀.isConformalAt v v₀ hy').trans (hψf _ fun h1 => hy' (hDB (har 8).2 h1)).symm).comp
    (ψ 1).symm.contMDiff
  have h2 : (f ∘ ψ 1) ∘ (ψ 1).symm = f := funext fun y => congrArg f ((ψ 1).apply_symm_apply y)
  exact h2 ▸ h1

end FurtherProofs.SingularCube
