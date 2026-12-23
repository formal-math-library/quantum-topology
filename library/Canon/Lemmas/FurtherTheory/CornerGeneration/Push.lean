/-
Stated SLn skein algebras under embeddings and for disjoint unions of surfaces.
-/
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Skein.SLnCut.Descent
import Canon.Lemmas.Skein.SLnCut.Summand
import Canon.Lemmas.Skein.SLnSkein.LinearDescent
import Canon.Lemmas.Skein.SLnTriangle.ArcPush
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Stated `SLₙ` skein algebras under embeddings and for disjoint unions

A relator of `SLₙ` skein theory is a combination of the webs of a move, and a map of webs which
carries them to the webs of a move with the same pictures carries the relator to a relator.  Hence
carrying webs along an embedding of surfaces gives a homomorphism of stated skein algebras, and on
a surface with two complementary summands a linear map is given by linear maps of the two parts.

## Main results

* `FurtherTheory.CornerGeneration.exists_isMove_of_mem_relators`: the move of a relator.
* `FurtherTheory.CornerGeneration.exists_algHom_pushWeb`: webs carried along an embedding.
* `FurtherTheory.CornerGeneration.exists_linearMap_tmul_webPart`: linear maps of the two parts.
-/

open scoped Manifold ContDiff TensorProduct
open Set

universe u

noncomputable section

namespace FurtherTheory.CornerGeneration

open Skein

section Relators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {n : ℕ} {o : Manifold.Orientation I S}
  {R : Type*} [CommRing R] {v : Rˣ}

/-- **The move of a relator.**  A relator is a combination of the webs of a move in a ball or at a
wall, and a map of webs to a surface that carries them to the webs of a move with the same
pictures carries the relator to a relator. -/
theorem exists_isMove_of_mem_relators (I' : ModelWithCorners ℝ E' H') {c : FramedWeb I S n →₀ R}
    (hc : c ∈ FramedWeb.interiorRelators n o (v ^ 2) ∪ FramedWeb.wallRelators n o v) :
    ∃ (κ : Type) (_ : κ) (W : κ → FramedWeb I S n), c ∈ Finsupp.supported R R (range W) ∧
      ((∃ A V, FramedWeb.IsBallMove o W A V ∧
          ∀ {T : Type u} [TopologicalSpace T] [ChartedSpace H' T] [IsManifold I' ∞ T]
            {o' : Manifold.Orientation I' T} (Φ : FramedWeb I S n → FramedWeb I' T n),
            FramedWeb.IsBallMove o' (fun i => Φ (W i)) A V → c.mapDomain Φ ∈
              FramedWeb.interiorRelators n o' (v ^ 2) ∪ FramedWeb.wallRelators n o' v) ∨
        ∃ A V U, FramedWeb.IsWallMove o W A V U ∧
          ∀ {T : Type u} [TopologicalSpace T] [ChartedSpace H' T] [IsManifold I' ∞ T]
            {o' : Manifold.Orientation I' T} (Φ : FramedWeb I S n → FramedWeb I' T n),
            FramedWeb.IsWallMove o' (fun i => Φ (W i)) A V U → c.mapDomain Φ ∈
              FramedWeb.interiorRelators n o' (v ^ 2) ∪ FramedWeb.wallRelators n o' v) := by
  have sgl : ∀ {κ : Type} (W : κ → FramedWeb I S n) (i : κ) (a : R),
      Finsupp.single (W i) a ∈ Finsupp.supported R R (range W) := fun W i a =>
    Finsupp.single_mem_supported R a ⟨i, rfl⟩
  have sum : ∀ {κ : Type} [Fintype κ] (W₀ : FramedWeb I S n) (W : κ → FramedWeb I S n) (a : κ → R),
      Finsupp.single W₀ 1 - ∑ k, Finsupp.single (W k) (a k) ∈
        Finsupp.supported R R (range fun i : Option κ => i.elim W₀ W) := fun W₀ W a =>
    sub_mem (sgl (fun i : Option _ => i.elim W₀ W) none 1)
      (sum_mem fun k _ => sgl (fun i : Option _ => i.elim W₀ W) (some k) (a k))
  have opt : ∀ {κ : Type} {T : Type u} [TopologicalSpace T] [ChartedSpace H' T]
      [IsManifold I' ∞ T] (Φ : FramedWeb I S n → FramedWeb I' T n) (W₀ : FramedWeb I S n)
      (W : κ → FramedWeb I S n),
      (fun i : Option κ => Φ (i.elim W₀ W)) = fun i => i.elim (Φ W₀) fun k => Φ (W k) :=
    fun Φ W₀ W => funext fun i => by cases i <;> rfl
  rcases hc with (((⟨W, hW, rfl⟩ | ⟨W, hW, rfl⟩) | ⟨W, hW, rfl⟩) | ⟨W₀, W, hW, rfl⟩) |
    (((⟨b, W₀, W, hW, rfl⟩ | ⟨b, i, k, W, hW, rfl⟩) | ⟨b, W₀, W, hW, rfl⟩) |
      ⟨b, i, k, W, hW, rfl⟩)
  · refine ⟨_, 0, W, sub_mem (sub_mem (sgl W _ _) (sgl W _ _)) (sgl W _ _), .inl ⟨_, _, hW,
      fun Φ h => .inl (.inl (.inl (.inl ⟨_, h, ?_⟩)))⟩⟩
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
  · refine ⟨_, 0, W, sub_mem (sgl W _ _) (sgl W _ _), .inl ⟨_, _, hW,
      fun Φ h => .inl (.inl (.inl (.inr ⟨_, h, ?_⟩)))⟩⟩
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
  · refine ⟨_, 0, W, sub_mem (sgl W _ _) (sgl W _ _), .inl ⟨_, _, hW,
      fun Φ h => .inl (.inl (.inr ⟨_, h, ?_⟩))⟩⟩
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
  · refine ⟨_, none, _, sum W₀ W _, .inl ⟨_, _, hW,
      fun Φ h => .inl (.inr ⟨Φ W₀, fun σ => Φ (W σ), opt Φ W₀ W ▸ h, ?_⟩)⟩⟩
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_finsetSum]
  · refine ⟨_, none, _, sum W₀ W _, .inr ⟨_, _, _, hW,
      fun Φ h => .inr (.inl (.inl (.inl ⟨b, Φ W₀, fun σ => Φ (W σ), opt Φ W₀ W ▸ h, ?_⟩)))⟩⟩
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_finsetSum]
  · refine ⟨_, 0, W, sub_mem (sgl W _ _) (sgl W _ _), .inr ⟨_, _, _, hW,
      fun Φ h => .inr (.inl (.inl (.inr ⟨b, i, k, _, h, ?_⟩)))⟩⟩
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
  · refine ⟨_, none, _, sum W₀ W _, .inr ⟨_, _, _, hW,
      fun Φ h => .inr (.inl (.inr ⟨b, Φ W₀, fun σ => Φ (W σ), opt Φ W₀ W ▸ h, ?_⟩))⟩⟩
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_finsetSum]
  · refine ⟨_, 0, W, sub_mem (sub_mem (sgl W _ _) (sgl W _ _)) (sgl W _ _), .inr ⟨_, _, _, hW,
      fun Φ h => .inr (.inr ⟨b, i, k, _, h, ?_⟩)⟩⟩
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]

omit [FiniteDimensional ℝ E] in
/-- A function on webs given by a linear map through a map of webs to another surface vanishes on
a relator that goes to a relator. -/
theorem sum_smul_eq_zero {I' : ModelWithCorners ℝ E' H'} {T : Type*} [TopologicalSpace T]
    [ChartedSpace H' T] [IsManifold I' ∞ T] {o' : Manifold.Orientation I' T} {M : Type*}
    [AddCommGroup M] [Module R M] {c : FramedWeb I S n →₀ R}
    (Φ : FramedWeb I S n → FramedWeb I' T n) (L : StatedSLnSkein n o' R v →ₗ[R] M)
    (hΦ : c.mapDomain Φ ∈
      FramedWeb.interiorRelators n o' (v ^ 2) ∪ FramedWeb.wallRelators n o' v)
    {f : FramedWeb I S n → M}
    (hf : ∀ W ∈ c.support, f W = L (StatedSLnSkein.mk o' R v (Φ W))) :
    (c.sum fun W r => r • f W) = 0 := by
  have h : RingQuot.mkAlgHom R (statedSLnSkeinRel n o' R v)
      (Finsupp.linearCombination R (FreeAlgebra.ι R) (c.mapDomain Φ)) = 0 :=
    (RingQuot.mkAlgHom_rel R (.inr (.inl ⟨_, hΦ, rfl, rfl⟩))).trans (map_zero _)
  rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, map_finsuppSum] at h
  refine Eq.trans ?_ ((congrArg L h).trans (map_zero L))
  rw [map_finsuppSum]
  refine Finset.sum_congr rfl fun W hW => ?_
  dsimp only
  rw [hf W hW, map_smul, map_smul]
  rfl

end Relators

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {T : Type*} [TopologicalSpace T]
  [ChartedSpace H T] [IsManifold I ∞ T] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o₀ : Manifold.Orientation I T} {o : Manifold.Orientation (𝓡∂ 2) S} {χ : T → S} {n : ℕ}

/-- An embedding that preserves orientation carries moves in a ball to moves in a ball. -/
theorem isBallMove_pushWeb (h : SLnTriangle.IsPushMap I (𝓡∂ 2) (Prod.map χ (id : ℝ → ℝ)))
    (hχ : ContMDiff I (𝓡∂ 2) ∞ χ) (ho : o₀.Preserves o χ) {ι : Type*} {W : ι → FramedWeb I T n}
    {A : ι → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    {V : ι → Set (EuclideanSpace ℝ (Fin 3))} (hW : FramedWeb.IsBallMove o₀ W A V) :
    FramedWeb.IsBallMove o (fun i => h.pushWeb (W i)) A V := by
  obtain ⟨φ, ⟨hφ, hφo, hφi⟩, hpic, hag⟩ := hW
  have hpres : (thickenedOrientation o₀).Preserves (thickenedOrientation o)
      (Prod.map χ (id : ℝ → ℝ)) :=
    ho.prodMap (Manifold.Orientation.Preserves.id _) (hχ.mdifferentiable (by simp))
      mdifferentiable_id
  refine ⟨Prod.map χ id ∘ φ, ⟨h.contMDiff.comp hφ, fun q => ?_, h.injective.comp_injOn hφi⟩,
    fun i => h.hasPicture (hφ.mdifferentiable (by simp)) (fun _ _ => .refl _ _) (hpic i),
    fun i j => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hpres (φ q)) (hφo q) (h.mdifferentiableAt _)
      ((hφ q).mdifferentiableAt (by simp))
  · rw [image_comp]
    exact h.agreeOutside (hag i j)

omit [FiniteDimensional ℝ E] in
/-- An embedding carries a stack of webs to the stack of their images. -/
theorem isStack_pushWeb (h : SLnTriangle.IsPushMap I (𝓡∂ 2) (Prod.map χ (id : ℝ → ℝ)))
    {W₁ W₂ W : FramedWeb I T n} (hW : FramedWeb.IsStack W₁ W₂ W) :
    FramedWeb.IsStack (h.pushWeb W₁) (h.pushWeb W₂) (h.pushWeb W) := by
  obtain ⟨U₁, U₂, h₁, h₂, hpos, hneg, hf, hv, hs⟩ := hW
  refine ⟨h.pushWeb U₁, h.pushWeb U₂, h.pushWeb_isotopic h₁, h.pushWeb_isotopic h₂, ?_, ?_,
    (congrArg _ hf).trans (image_union _ _ _), (congrArg _ hv).trans (image_union _ _ _),
    fun k => (congrArg _ (hs k)).trans (image_union _ _ _)⟩
  all_goals
    rw [h.pushWeb_carrier]
    rintro _ ⟨z, hz, rfl⟩
  exacts [hpos z hz, hneg z hz]

/-- **Carrying webs along an embedding** that preserves orientation and walls is a homomorphism of
stated skein algebras. -/
theorem exists_algHom_pushWeb {R : Type*} [CommRing R] {v : Rˣ}
    (h : SLnTriangle.IsPushMap I (𝓡∂ 2) (Prod.map χ (id : ℝ → ℝ)))
    (hχ : ContMDiff I (𝓡∂ 2) ∞ χ) (ho : o₀.Preserves o χ) :
    ∃ φ : StatedSLnSkein n o₀ R v →ₐ[R] StatedSLnSkein n o R v,
      ∀ W, φ (StatedSLnSkein.mk o₀ R v W) = StatedSLnSkein.mk o R v (h.pushWeb W) := by
  let G : FreeAlgebra R (FramedWeb I T n) →ₐ[R] StatedSLnSkein n o R v :=
    FreeAlgebra.lift R fun W => StatedSLnSkein.mk o R v (h.pushWeb W)
  have hG : ∀ W, G (FreeAlgebra.ι R W) = StatedSLnSkein.mk o R v (h.pushWeb W) :=
    FreeAlgebra.lift_ι_apply _
  have rel : ∀ ⦃x y⦄, statedSLnSkeinRel n o₀ R v x y → G x = G y := by
    rintro _ _ (⟨W, W', hi, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨W₁, W₂, W, hW, rfl, rfl⟩)
    · rw [hG, hG, StatedSLnSkein.mk_eq_of_isotopic (h.pushWeb_isotopic hi)]
    · rw [map_zero, Finsupp.linearCombination_apply, map_finsuppSum]
      simp only [map_smul]
      refine sum_smul_eq_zero h.pushWeb LinearMap.id ?_ fun W _ => hG W
      obtain ⟨κ, -, W, -, ⟨A, V, hW, hΦ⟩ | ⟨A, V, U, hW, hΦ⟩⟩ :=
        exists_isMove_of_mem_relators (𝓡∂ 2) hc
      exacts [hΦ _ (isBallMove_pushWeb h hχ ho hW), hΦ _ (h.isWallMove hχ ho hW)]
    · rw [hG, map_one, h.pushWeb_empty]
      exact (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)
    · rw [map_mul, hG, hG, hG]
      exact (map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel R
        (.inr (.inr (.inr ⟨_, _, _, isStack_pushWeb h hW, rfl, rfl⟩))))
  exact ⟨RingQuot.liftAlgHom R ⟨G, rel⟩, fun W =>
    (RingQuot.liftAlgHom_mkAlgHom_apply R G _ _).trans (hG W)⟩

end Push

section Summands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S₁ S₂ : Type u} {S : Type*}
  [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁] [TopologicalSpace S₂]
  [ChartedSpace H S₂] [IsManifold I ∞ S₂] [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {o₁ : Manifold.Orientation I S₁} {o₂ : Manifold.Orientation I S₂}
  {o : Manifold.Orientation I S} {j₁ : S₁ → S} {r₁ : S → S₁} {j₂ : S₂ → S} {r₂ : S → S₂} {n : ℕ}

/-- **Linear maps of the two parts.**  On a surface with two complementary summands the values of
linear maps at the parts of a web over the summands give a linear map to the tensor product. -/
theorem exists_linearMap_tmul_webPart {R : Type*} [CommRing R] {v : Rˣ} {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (h₁ : IsSummand o₁ o j₁ r₁) (h₂ : IsSummand o₂ o j₂ r₂)
    (hdisj : Disjoint (range j₁) (range j₂)) (hcover : range j₁ ∪ range j₂ = univ)
    (f₁ : StatedSLnSkein n o₁ R v →ₗ[R] M₁) (f₂ : StatedSLnSkein n o₂ R v →ₗ[R] M₂) :
    ∃ F : StatedSLnSkein n o R v →ₗ[R] M₁ ⊗[R] M₂, ∀ W, F (StatedSLnSkein.mk o R v W) =
      f₁ (StatedSLnSkein.mk o₁ R v (h₁.webPart W)) ⊗ₜ[R]
        f₂ (StatedSLnSkein.mk o₂ R v (h₂.webPart W)) := by
  refine StatedSLnSkein.exists_linearMap_of_invariant _ (fun W W' hW => ?_) fun c hc => ?_
  · rw [StatedSLnSkein.mk_eq_of_isotopic (h₁.webPart_isotopic hW),
      StatedSLnSkein.mk_eq_of_isotopic (h₂.webPart_isotopic hW)]
  obtain ⟨κ, i₀, W, hsupp, hmove⟩ := exists_isMove_of_mem_relators I hc
  have key₁ : c.mapDomain h₁.webPart ∈
        FramedWeb.interiorRelators n o₁ (v ^ 2) ∪ FramedWeb.wallRelators n o₁ v →
      (∀ i, h₂.webPart (W i) = h₂.webPart (W i₀)) → (c.sum fun W r =>
        r • (f₁ (StatedSLnSkein.mk o₁ R v (h₁.webPart W)) ⊗ₜ[R]
          f₂ (StatedSLnSkein.mk o₂ R v (h₂.webPart W)))) = 0 := fun hm he =>
    sum_smul_eq_zero _ ((TensorProduct.mk R M₁ M₂).flip
      (f₂ (StatedSLnSkein.mk o₂ R v (h₂.webPart (W i₀)))) ∘ₗ f₁) hm fun U hU => by
        obtain ⟨i, rfl⟩ := hsupp hU
        rw [he i]
        rfl
  have key₂ : c.mapDomain h₂.webPart ∈
        FramedWeb.interiorRelators n o₂ (v ^ 2) ∪ FramedWeb.wallRelators n o₂ v →
      (∀ i, h₁.webPart (W i) = h₁.webPart (W i₀)) → (c.sum fun W r =>
        r • (f₁ (StatedSLnSkein.mk o₁ R v (h₁.webPart W)) ⊗ₜ[R]
          f₂ (StatedSLnSkein.mk o₂ R v (h₂.webPart W)))) = 0 := fun hm he =>
    sum_smul_eq_zero _ (TensorProduct.mk R M₁ M₂
      (f₁ (StatedSLnSkein.mk o₁ R v (h₁.webPart (W i₀)))) ∘ₗ f₂) hm fun U hU => by
        obtain ⟨i, rfl⟩ := hsupp hU
        rw [he i]
        rfl
  rcases hmove with ⟨A, V, ⟨φ, hφ, hp, ha⟩, hΦ⟩ | ⟨A, V, U, ⟨ψ, f, hψ, hf, hp, ha, hn⟩, hΦ⟩
  · rcases mem_range_prodMap_or_of_isCompl ⟨hdisj, codisjoint_iff.2 hcover⟩ (φ 0) with
      ⟨h0, h0'⟩ | ⟨h0, h0'⟩
    · exact key₁ (hΦ _ (h₁.isBallMove_webPart hφ h0 hp ha)) fun i =>
        h₂.webPart_eq_of_agreeOutside ((h₂.disjoint_range_of_notMem hφ.1.continuous h0').mono_left
          (image_subset_range _ _)) (ha i i₀)
    · exact key₂ (hΦ _ (h₂.isBallMove_webPart hφ h0 hp ha)) fun i =>
        h₁.webPart_eq_of_agreeOutside ((h₁.disjoint_range_of_notMem hφ.1.continuous h0').mono_left
          (image_subset_range _ _)) (ha i i₀)
  · rcases hcover.ge (mem_univ (ψ 0)) with h0 | h0
    · exact key₁ (hΦ _ (h₁.isWallMove_webPart hψ hf h0 hp ha hn)) fun i =>
        h₂.webPart_eq_of_agreeOutside ((h₂.disjoint_range_prodMap_of_notMem hψ.1.continuous
          (disjoint_left.1 hdisj h0) f).mono_left (image_subset_range _ _)) (ha i i₀)
    · exact key₂ (hΦ _ (h₂.isWallMove_webPart hψ hf h0 hp ha hn)) fun i =>
        h₁.webPart_eq_of_agreeOutside ((h₁.disjoint_range_prodMap_of_notMem hψ.1.continuous
          (disjoint_right.1 hdisj h0) f).mono_left (image_subset_range _ _)) (ha i i₀)

end Summands

end FurtherTheory.CornerGeneration
