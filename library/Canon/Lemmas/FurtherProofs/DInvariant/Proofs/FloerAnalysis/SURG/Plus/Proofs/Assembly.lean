import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Plus.Proofs.TriangleData
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleTheorem

/-!
# The triangle of `+` of surgeries from models

For small widths the quadruples of a frame of the surgery triangle are models and their tops are
cycles with product zero in every multiplicity.  With the weighted inputs for generic paths and
families and invariance along moves, the total plus groups of a manifold and of its two
surgeries form an exact triangle.

## Main definitions

* `FloerAnalysis.Surgery.Plus.HasPlusTops F`: the tops of the quadruples of small width.
* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus.HasPlusTriangleFacts`: the weighted inputs
  for all quadruples.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus.exists_plus_triangle_of_models`: the exact
  triangle of `+`.
* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus.surgery_exact_triangle_of_models`: the
  triangles of both flavours. -/

open Set Manifold3 HeegaardFloer FloerAnalysis.FlavourLevels
  FurtherProofs.DInvariant.FloerAnalysis.FlavourLevels

open scoped Manifold ContDiff Topology Polynomial

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

open FurtherProofs.DInvariant

variable {M : MultiDiagram 4} {Δ : MultiAnalyticData M} {e : ℕ} {c : Fin e → Circle → M.Surface}
  {Q K : Set M.Surface} {circ : M.Surface → Fin M.d} {lo hi : M.Surface → ℝ}
  {ch : M.Surface → OpenPartialHomeomorph (univ : Set M.Surface) ℂ}
  {q : M.Surface → ZMod 4 → M.Surface} {z : Finset M.Surface}
  {O O' : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d))}
  {θ : M.Generator 1 2} {θ' : M.Generator 2 3}
  {g : M.Generator 0 1 ⊕ M.Generator 0 3 ≃ M.Generator 0 2}

/-- A model stays one for fewer paths near the complex structure. -/
theorem TriangleModel.mono (H : TriangleModel Δ c Q K circ lo hi ch q z O θ θ' g) (hO : O' ⊆ O)
    (hn : O' ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d))) :
    TriangleModel Δ c Q K circ lo hi ch q z O' θ θ' g :=
  { H with
    nhds := hn
    product := fun J₁ a J₂ b J₃ c => H.product J₁ (hO a) J₂ (hO b) J₃ (hO c)
    diag₁ := fun J₁ a J₂ b J₃ c => H.diag₁ J₁ (hO a) J₂ (hO b) J₃ (hO c)
    diag₂ := fun J₁ a J₂ b J₃ c => H.diag₂ J₁ (hO a) J₂ (hO b) J₃ (hO c) }

namespace Plus

/-- The tops stay ones for fewer paths. -/
theorem PlusTops.mono (T : PlusTops Δ O θ θ') (hO : O' ⊆ O) : PlusTops Δ O' θ θ' :=
  { T with
    product := T.product.imp fun _ h =>
      ⟨h.1, fun J hJ hJO => h.2 J hJ fun i j hij => hO (hJO i j hij)⟩ }

/-- For small widths of a frame in general position for the auxiliary family the tops of the
quadruples are cycles with product zero in every multiplicity, for suitable data and paths near
the complex structure. -/
def HasPlusTops {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {t : ℕ} (F : TriangleFrame S t) : Prop :=
  F.IsAuxGeneric → ∀ (hS : _root_.Surface.IsOfType S (t + 1) 0 0) (Q K : Set S)
    (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
    (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
    HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q →
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
      ∀ (h : F.IsSmall Q K circ lo hi ch q hε hε')
        (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ),
        ∃ Δ : MultiAnalyticData (F.quadruple h hS hc),
          ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (F.quadruple h hS hc).Surface
            (F.quadruple h hS hc).d)),
          PlusTops Δ O (h.topFirst hS hc) (h.topSecond hS hc)

/-- The weighted inputs hold for generic paths and families of every admissible quadruple with
one basepoint. -/
def HasPlusTriangleFacts : Prop :=
  ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M), M.k = 1 → M.IsAdmissible →
    Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun L _ => PlusFacts M J L

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube L}
  {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
  {o₀ : Manifold.Orientation (𝓡 3) M₀}
  {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
  {o₁ : Manifold.Orientation (𝓡 3) M₁}
  (I : PlusMoveInputs) (hsq : HasPlusSquareZero) (hfacts : HasPlusTriangleFacts)
  (hmodels : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {t : ℕ} (F : TriangleFrame S t), HasTriangleModels F)
  (htops : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {t : ℕ} (F : TriangleFrame S t), HasPlusTops F)
  (h₀ : IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) o₀)
  (h₁ : IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => 1) o₁)

include I hsq hfacts hmodels htops h₀ h₁

/-- **The exact triangle of `+` of surgeries**, from models of the surgery triangle. -/
theorem exists_plus_triangle_of_models :
    ∃ (A B C : ModuleCat.{0} (ZMod 2)[X]), IsTotalPlusHomology oY A ∧
      IsTotalPlusHomology o₀ B ∧ IsTotalPlusHomology o₁ C ∧
      ∃ (f : A →ₗ[(ZMod 2)[X]] B) (g : B →ₗ[(ZMod 2)[X]] C) (h : C →ₗ[(ZMod 2)[X]] A),
        Function.Exact f g ∧ Function.Exact g h ∧ Function.Exact h f := by
  classical
  have := compactSpace_surgery h₀
  have := compactSpace_surgery h₁
  have := connectedSpace_surgery h₀
  have := connectedSpace_surgery h₁
  obtain ⟨S, _, _, _, _, _, _, n, F, hS, ⟨U, P, -, -, hfing, hU⟩, hgen, hpairs⟩ :=
    exists_triangleDiagrams h₀.2.1 h₀ h₁
  have hcoarse : ∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem)
      {F.base} φ → (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
      ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0 :=
    fun φ hφ hpos => F.coarse_eq_zero hfing hU hφ hpos
  -- weighted points and a small width
  obtain ⟨z, hzoff, hzmeet, hzsum⟩ := F.exists_weighted_points hcoarse
  obtain ⟨Q, K, circ, lo, hi, ch, q, hEQ, hfar, ε₀, hε₀, hsmall⟩ :=
    F.exists_isSmall (z.finite_toSet.insert F.base) (mem_insert _ _)
      (insert_subset ⟨mem_univ _, fun hm => hm.elim F.base_notMem F.base_notMem_coarse⟩ hzoff)
  obtain ⟨ε₁, hε₁, hmodel⟩ := hmodels F hS hcoarse Q K circ lo hi ch q hfar z
    ((subset_insert _ _).trans hEQ) hzmeet hzsum
  obtain ⟨ε₂, hε₂, htop⟩ := htops F hgen hS Q K circ lo hi ch q hfar
  set ε := min (min (min ε₀ ε₁) ε₂) 1 / 2 with hε_def
  have hm : 0 < min (min (min ε₀ ε₁) ε₂) 1 := lt_min (lt_min (lt_min hε₀ hε₁) hε₂) one_pos
  have hε : 0 < ε := half_pos hm
  obtain ⟨hlt', hε'⟩ := lt_min_iff.1 (half_lt_self hm : ε < _)
  obtain ⟨hlt'', hlt₂⟩ := lt_min_iff.1 hlt'
  obtain ⟨hlt₀, hlt₁⟩ := lt_min_iff.1 hlt''
  have h := hsmall ε hε hε'.le hlt₀
  obtain ⟨hc, hM₀, hM₁, hMY⟩ := hpairs Q K circ lo hi ch q ε hε hε'.le h
  obtain ⟨hadm, -, hO⟩ := hmodel ε hε hε'.le hlt₁ h hc
  obtain ⟨Δ, O', hO', T'⟩ := htop ε hε hε'.le hlt₂ h hc
  obtain ⟨g, hgw, hgs⟩ := h.exists_matching hS hc
  obtain ⟨O, H⟩ := hO Δ g hgw hgs
  exact exists_triangle_of_data I hsq rfl hadm hMY hM₀ hM₁ (hasTriangleData_of_model
    (H.mono inter_subset_left (Filter.inter_mem H.nhds hO'))
    (T'.mono inter_subset_right) rfl hadm hsq (hfacts _ Δ rfl hadm))

/-- **The surgery exact triangles of the total groups**, from invariance along moves, the triangle
of the hat homologies of diagrams and the models. -/
theorem surgery_exact_triangle_of_models (I₀ : BP.MoveInputs) (hhat : HasHatTriangle oY o₀ o₁) :
    ConnectedSpace M₀ ∧ ConnectedSpace M₁ ∧
    ((∃ A : ModuleCat.{0} (ZMod 2), IsTotalHatHomology oY A) ∧
      (∃ B : ModuleCat.{0} (ZMod 2), IsTotalHatHomology o₀ B) ∧
      ∃ C : ModuleCat.{0} (ZMod 2), IsTotalHatHomology o₁ C) ∧
    ((∃ A : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology oY A) ∧
      (∃ B : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology o₀ B) ∧
      ∃ C : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology o₁ C) ∧
    (∀ A B C : ModuleCat.{0} (ZMod 2), IsTotalHatHomology oY A → IsTotalHatHomology o₀ B →
      IsTotalHatHomology o₁ C →
      ∃ (f : A →ₗ[ZMod 2] B) (g : B →ₗ[ZMod 2] C) (h : C →ₗ[ZMod 2] A),
        Function.Exact f g ∧ Function.Exact g h ∧ Function.Exact h f) ∧
    ∀ A B C : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology oY A → IsTotalPlusHomology o₀ B →
      IsTotalPlusHomology o₁ C →
      ∃ (f : A →ₗ[(ZMod 2)[X]] B) (g : B →ₗ[(ZMod 2)[X]] C) (h : C →ₗ[(ZMod 2)[X]] A),
        Function.Exact f g ∧ Function.Exact g h ∧ Function.Exact h f := by
  have := compactSpace_surgery h₀
  have := compactSpace_surgery h₁
  have := connectedSpace_surgery h₀
  have := connectedSpace_surgery h₁
  exact ⟨inferInstance, inferInstance, surgery_exact_triangle_of_parts I₀ I hsq hhat
    (exists_plus_triangle_of_models I hsq hfacts hmodels htops h₀ h₁)⟩

end Plus

end FurtherProofs.DInvariant.FloerAnalysis.Surgery
