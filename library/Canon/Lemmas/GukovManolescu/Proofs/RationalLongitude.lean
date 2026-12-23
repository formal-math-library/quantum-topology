/-
The Seifert framing of a plumbed knot is its rational longitude.
-/
import Canon.Bridge.Proofs.Lescop.KnotExteriorLongitude
import Canon.GukovManolescu.PlumbedComplement
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Linking
import Canon.Lemmas.GukovManolescu.AttachChain
import Canon.Lemmas.GukovManolescu.PushedKnot
import Canon.Lemmas.GukovManolescu.SeifertFraming
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgeryMoves
import Canon.Lemmas.Knot.TubeRadialPath
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold3.SurgeryKnotGroup

/-!
# The rational longitude of a plumbed knot

A leaf of weight `0` at the vertex `v` of a plumbing graph gives a knot in the plumbed manifold of
the graph, with its blackboard longitude `λ`.  The Seifert framing coefficient of the fibre over `v`
is the number `m` for which `λ + m μ` vanishes in the rational homology of the complement.

## Main result

* `Plumbing.Graph.isSeifertFraming_iff_tmul_eq_zero`
-/

open Knot FundamentalGroup
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Plumbing.Graph

variable {s : ℕ}

section Leaf

variable {Γ : Graph s} {v : Fin s}

/-- The linking matrix of a graph with a leaf of weight `0`: the old entries. -/
private theorem linkingMatrix_leaf_castSucc (j i : Fin s) :
    (Γ.attachChain v ![0]).linkingMatrix j.castSucc i.castSucc = Γ.linkingMatrix j i := by
  classical
  have h : (j.castSucc = i.castSucc) = (j = i) := propext (Fin.castSucc_injective s).eq_iff
  simp only [linkingMatrix, Matrix.of_apply, h]
  refine if_congr Iff.rfl (weight_attachChain_castAdd _ _ _ j) (if_congr ?_ rfl rfl)
  exact adj_attachChain_castAdd_castAdd _ _ _ j i

/-- The linking matrix of a graph with a leaf of weight `0`: the column of the leaf. -/
private theorem linkingMatrix_leaf_last (j : Fin s) :
    (Γ.attachChain v ![0]).linkingMatrix j.castSucc (Fin.last s) = if j = v then 1 else 0 := by
  classical
  simp only [linkingMatrix, Matrix.of_apply, if_neg (Fin.castSucc_lt_last j).ne]
  refine if_congr ?_ rfl rfl
  exact (adj_attachChain_castAdd_natAdd _ _ _ j 0).trans (and_iff_left rfl)

/-- The linking matrix of a graph with a leaf of weight `0`: the row of the leaf. -/
private theorem linkingMatrix_last {W : Type*} [AddCommGroup W] (X : Fin (s + 1) → W) :
    ∑ i, (Γ.attachChain v ![0]).linkingMatrix (Fin.last s) i • X i = X v.castSucc := by
  classical
  have h : (Γ.attachChain v ![0]).linkingMatrix (Fin.last s) (Fin.last s) = 0 := by
    simp only [linkingMatrix, Matrix.of_apply, if_true]
    exact weight_attachChain_natAdd _ _ _ 0
  rw [Fin.sum_univ_castSucc, h, zero_smul, add_zero, Finset.sum_eq_single v]
  · rw [← linkingMatrix_transpose, Matrix.transpose_apply, linkingMatrix_leaf_last, if_pos rfl,
      one_smul]
  · intro i _ hi
    rw [← linkingMatrix_transpose, Matrix.transpose_apply, linkingMatrix_leaf_last, if_neg hi,
      zero_smul]
  · exact fun h => absurd (Finset.mem_univ v) h

end Leaf

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Link (𝓡 3) M 1} {U : Tube K}

/-- The group of a plumbed knot is that of the plumbing link modulo the parallels of the other
components. -/
private theorem exists_groupHom {G : Graph (s + 1)}
    (h : FurtherTheory.IsPlumbedKnotComplement G (Fin.last s) o U) :
    ∃ (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + 1)) (T : Tube L)
      (ε : Fin (s + 1) → ℤ) (ρ : FundamentalGroup L.complement (T.basePoint (Fin.last s)) →*
        FundamentalGroup K.complement (U.basePoint 0)),
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧ (∀ i, ε i * ε i = 1) ∧
      (∀ i k, L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1) i k =
        ε i * ε k * G.linkingMatrix i k) ∧
      Function.Surjective ρ ∧ ρ (T.meridianClass (Fin.last s)) = U.meridianClass 0 ∧
      ρ (T.parallelClass (Fin.last s)) = U.parallelClass 0 ∧
      ∀ P : ∀ i : Fin s, Path (T.basePoint i.castSucc) (T.basePoint (Fin.last s)),
        ρ.ker = Subgroup.normalClosure (Set.range fun i =>
          fundamentalGroupMulEquivOfPath (P i) (T.parallelClass i.castSucc)) := by
  obtain ⟨L, T, φ, hL, hT, hφ, hU⟩ := h
  obtain ⟨ε, hε, hεL⟩ := FurtherTheory.exists_signs_of_isPlumbingLink hL
  obtain ⟨K', U', -, hU'⟩ := hφ.exists_pushedTube hT (Fin.succAbove_ne (Fin.last s))
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  let U₁ : Tube K := U'.copy K fun i t => by
    rw [Fin.fin_one_eq_zero i, ← U.core, hU t 0 (by simp), ← U'.core, hU']
  have hU₁ : ∀ x, U₁ 0 x = φ (T (Fin.last s) x) := fun x => hU' 0 x
  have hφ' : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (T.sublink Fin.castSuccEmb)
      (fun _ => 0) (fun _ => 1) o φ := hφ.of_equiv _ (Equiv.refl _) fun i x => by
    show T i.castSucc x = T ((Fin.last s).succAbove i) x
    rw [Fin.succAbove_last]
  obtain ⟨f, hf, hfg⟩ := hφ'.exists_map_complement (fun _ _ => rfl) hU₁
  set b := T.basePoint (Fin.last s) with hb
  obtain ⟨δ, hδ⟩ := U.exists_path_transport_radial 0 (c := 1) (y := f b) one_pos (by
    rw [hf, Complex.ofReal_one, hU 0 1 (by simp)]
    rfl)
  have hloop : ∀ a c : ℤ, fundamentalGroupMulEquivOfPath δ (FundamentalGroup.map f b
      (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop (Fin.last s) a c)))) =
      fromPath (Path.Homotopic.Quotient.mk (U.torusLoop 0 a c)) := fun a c =>
    hδ a c ((T.torusLoop (Fin.last s) a c).map f.continuous) fun r => by
      show (f (T.torusLoop (Fin.last s) a c r) : M) = _
      rw [hf, Complex.ofReal_one, one_mul, hU _ _ (le_of_eq ?_)]
      · rfl
      · rw [show (a : ℂ) * (2 * Real.pi * (r : ℝ)) * Complex.I =
          ((a * (2 * Real.pi * r) : ℝ) : ℂ) * Complex.I by push_cast; rfl,
          Complex.norm_exp_ofReal_mul_I]
  refine ⟨L, T, ε, (fundamentalGroupMulEquivOfPath δ).toMonoidHom.comp (FundamentalGroup.map f b),
    hT, hε, hεL, (fundamentalGroupMulEquivOfPath δ).surjective.comp (hfg b).1, hloop 1 0,
    hloop 0 1, fun P => ?_⟩
  rw [← (hfg b).2 P]
  ext c
  simp [MonoidHom.mem_ker]

/-- The value of a homomorphism at a parallel, for a link whose linking matrix is that of a graph
up to the signs of an orientation. -/
private theorem toAdd_parallel_signs {n : ℕ}
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {A : Matrix (Fin n) (Fin n) ℤ}
    {ε : Fin n → ℤ} (hA : ∀ i k, L.linkingMatrix
      (fun i => (T.corePair i).sphereLinkingNumber 0 1) i k = ε i * ε k * A i k)
    {W : Type*} [AddCommGroup W] {y₀ : L.complement} (P : ∀ i, Path (T.basePoint i) y₀)
    (ξ : FundamentalGroup L.complement y₀ →* Multiplicative W) (j : Fin n) :
    (ξ (fundamentalGroupMulEquivOfPath (P j) (T.parallelClass j))).toAdd =
      ε j • ∑ i, A j i • ε i •
        (ξ (fundamentalGroupMulEquivOfPath (P i) (T.meridianClass i))).toAdd := by
  rw [T.toAdd_parallel_eq_sum hT P ξ j, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA, smul_smul, smul_smul]
  congr 1
  ring

/-- **The Seifert framing is the rational longitude.**  Let `U` cut out the complement of the knot
of a leaf of weight `0` at the vertex `v`, so that its parallel `λ` is the blackboard longitude.
The number `m` is the Seifert framing coefficient of the fibre over `v` exactly when the class
`λ + m μ` is zero in the first homology of the complement with rational coefficients. -/
theorem isSeifertFraming_iff_tmul_eq_zero {Γ : Graph s} {v : Fin s} (m : ℚ)
    (h : FurtherTheory.IsPlumbedKnotComplement (Γ.attachChain v ![0]) (Fin.last s) o U) :
    Γ.IsSeifertFraming v m ↔
      (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (U.parallelClass 0)) +
        m ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (U.meridianClass 0)) = 0 := by
  classical
  obtain ⟨L, T, ε, ρ, hT, hε, hB, hρ, hμ, hl, hker⟩ := exists_groupHom h
  have := L.pathConnectedSpace_complement_sphere
  let P : ∀ i : Fin (s + 1), Path (T.basePoint i) (T.basePoint (Fin.last s)) :=
    Fin.lastCases (Path.refl _) fun i => PathConnectedSpace.somePath _ _
  have hPl : P (Fin.last s) = Path.refl _ := Fin.lastCases_last
  have hdie : ∀ j : Fin s,
      ρ (fundamentalGroupMulEquivOfPath (P j.castSucc) (T.parallelClass j.castSucc)) = 1 :=
    fun j => by
      rw [← MonoidHom.mem_ker, hker fun i => P i.castSucc]
      exact Subgroup.subset_normalClosure ⟨j, rfl⟩
  constructor
  · intro hm
    let A := Additive (Abelianization (FundamentalGroup K.complement (U.basePoint 0)))
    let q : FundamentalGroup K.complement (U.basePoint 0) →* Multiplicative (ℚ ⊗[ℤ] A) :=
      { toFun := fun g => .ofAdd ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of g))
        map_one' := by rw [map_one, ofMul_one, TensorProduct.tmul_zero, ofAdd_zero]
        map_mul' := fun g g' => by
          rw [map_mul, ofMul_mul, TensorProduct.tmul_add, ofAdd_add] }
    let X : Fin (s + 1) → ℚ ⊗[ℤ] A := fun i => ε i •
      ((q.comp ρ) (fundamentalGroupMulEquivOfPath (P i) (T.meridianClass i))).toAdd
    have hpar : ∀ j, ((q.comp ρ) (fundamentalGroupMulEquivOfPath (P j)
        (T.parallelClass j))).toAdd = ε j • ∑ i, (Γ.attachChain v ![0]).linkingMatrix j i • X i :=
      toAdd_parallel_signs hT hB P (q.comp ρ)
    let Ψ : (Fin s → ℚ) × ℚ →ₗ[ℚ] ℚ ⊗[ℤ] A :=
      (Fintype.linearCombination ℚ fun i : Fin s => X i.castSucc).coprod
        (LinearMap.toSpanSingleton ℚ _ (X (Fin.last s)))
    have hΨ : ∀ a c, Ψ (a, c) = ∑ i, a i • X i.castSucc + c • X (Fin.last s) := fun a c => by
      simp [Ψ, Fintype.linearCombination_apply]
    have hspan : Submodule.span ℚ (Set.range (Γ.surgeryRelation v)) ≤ LinearMap.ker Ψ := by
      refine Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_)
      have h1 := congrArg (ε j.castSucc • ·) (hpar j.castSucc)
      simp only [MonoidHom.comp_apply, hdie j, map_one, toAdd_one, smul_zero, smul_smul, hε,
        one_smul, Fin.sum_univ_castSucc, linkingMatrix_leaf_last, linkingMatrix_leaf_castSucc] at h1
      rw [SetLike.mem_coe, LinearMap.mem_ker, surgeryRelation, hΨ, h1]
      simp only [Int.cast_smul_eq_zsmul, Pi.single_apply, ite_smul, one_smul, zero_smul]
    have h2 : X v.castSucc + m • X (Fin.last s) = 0 := by
      have h := hspan hm
      rw [LinearMap.mem_ker, Prod.smul_mk, Prod.mk_add_mk, hΨ] at h
      simpa [Pi.single_apply] using h
    have hl' : (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (U.parallelClass 0)) =
        ε (Fin.last s) • X v.castSucc := by
      have h := hpar (Fin.last s)
      rw [linkingMatrix_last, hPl, fundamentalGroupMulEquivOfPath_refl] at h
      rw [← h, ← hl]
      rfl
    have hμ' : (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (U.meridianClass 0)) =
        ε (Fin.last s) • X (Fin.last s) := by
      rw [smul_smul, hε, one_smul, hPl, fundamentalGroupMulEquivOfPath_refl, ← hμ]
      rfl
    rw [← mul_one m, ← smul_eq_mul, ← TensorProduct.smul_tmul', hl', hμ', smul_comm m, ← smul_add,
      h2, smul_zero]
  · intro h0
    let S := Submodule.span ℚ (Set.range (Γ.surgeryRelation v))
    let e : Fin (s + 1) → (Fin s → ℚ) × ℚ := Fin.lastCases (0, 1) fun i => (Pi.single i 1, 0)
    obtain ⟨ξ, hξ, -⟩ := T.exists_monoidHom_linkingMatrix hT P fun i => ε i • S.mkQ (e i)
    have hX : ∀ i, ε i • (ξ (fundamentalGroupMulEquivOfPath (P i) (T.meridianClass i))).toAdd =
        S.mkQ (e i) := fun i => by
      rw [show ξ (fundamentalGroupMulEquivOfPath (P i) (T.meridianClass i)) = _ from hξ i,
        toAdd_ofAdd, smul_smul, hε, one_smul]
    have hpar := toAdd_parallel_signs hT hB P ξ
    simp only [hX] at hpar
    have he : ∀ i : Fin s, e i.castSucc = (Pi.single i 1, 0) := fun i => Fin.lastCases_castSucc i
    have hel : e (Fin.last s) = (0, 1) := Fin.lastCases_last
    have hrow : ∀ j : Fin s, ∑ i, (Γ.attachChain v ![0]).linkingMatrix j.castSucc i • S.mkQ (e i) =
        0 := fun j => by
      have h1 : ∑ i, (Γ.attachChain v ![0]).linkingMatrix j.castSucc i • e i =
          Γ.surgeryRelation v j := by
        simp only [Fin.sum_univ_castSucc, linkingMatrix_leaf_last, linkingMatrix_leaf_castSucc, he,
          hel]
        refine Prod.ext (funext fun i => ?_) ?_
        · simp only [surgeryRelation, Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]
          split_ifs <;> simp [Pi.single_apply]
        · simp only [surgeryRelation, Prod.snd_add, Prod.snd_sum, Pi.single_apply]
          split_ifs <;> simp
      rw [← Finset.sum_congr rfl fun i _ => map_zsmul S.mkQ _ (e i), ← map_sum, h1]
      exact (Submodule.Quotient.mk_eq_zero S).2 (Submodule.subset_span ⟨j, rfl⟩)
    have hkill : ρ.ker ≤ ξ.ker := by
      rw [hker fun i => P i.castSucc]
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨j, rfl⟩
      refine toAdd_eq_zero.1 ?_
      rw [hpar, hrow, smul_zero]
    let η := ρ.liftOfSurjective hρ ⟨ξ, hkill⟩
    have hη : ∀ g, η (ρ g) = ξ g := fun g =>
      ρ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hρ) ⟨ξ, hkill⟩ g
    let g := (MonoidHom.toAdditiveLeft (Abelianization.lift η)).toIntLinearMap
    let F := TensorProduct.lift (LinearMap.mk₂ ℤ (fun (r : ℚ) a => r • g a)
      (fun r r' a => add_smul r r' _) (fun k r a => smul_assoc k r _)
      (fun r a a' => by rw [map_add, smul_add]) fun k r a => by rw [map_smul, smul_comm])
    have h1 := congrArg F h0
    rw [map_add, map_zero, TensorProduct.lift.tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      LinearMap.mk₂_apply] at h1
    have hgl : g (Additive.ofMul (Abelianization.of (U.parallelClass 0))) =
        ε (Fin.last s) • S.mkQ (e v.castSucc) := by
      have h := hpar (Fin.last s)
      rw [linkingMatrix_last fun i => S.mkQ (e i), hPl, fundamentalGroupMulEquivOfPath_refl] at h
      rw [← h, ← hη, hl]
      rfl
    have hgμ : g (Additive.ofMul (Abelianization.of (U.meridianClass 0))) =
        ε (Fin.last s) • S.mkQ (e (Fin.last s)) := by
      rw [← hX, smul_smul, hε, one_smul, hPl, fundamentalGroupMulEquivOfPath_refl,
        ← hη, hμ]
      rfl
    rw [hgl, hgμ, one_smul, smul_comm m, ← smul_add] at h1
    have h2 := congrArg (ε (Fin.last s) • ·) h1
    simp only [smul_smul, hε, one_smul, smul_zero] at h2
    rw [← map_smul, ← map_add, he, hel] at h2
    exact (Submodule.Quotient.mk_eq_zero S).1 h2

end Plumbing.Graph
