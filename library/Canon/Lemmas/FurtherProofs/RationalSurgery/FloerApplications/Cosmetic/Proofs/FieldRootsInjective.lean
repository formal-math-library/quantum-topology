/-
Classes of fields are determined by their root monodromy.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.Proofs.FieldRootsClasses
import Canon.Lemmas.FurtherProofs.RationalSurgery.SingularCohomology.Torsion

/-!
# The root monodromy determines the class

If the monodromy of two classes of fields is zero along every loop, a primitive of `p` times the
difference of their cocycles is, up to a coboundary, `p` times a primitive of the difference, so
the classes are equal.  Hence along a sequence of distinct classes whose steps have monodromy
`1` or `-1` along a generating loop all steps have one sign, and the step that closes it up has
it too.

Turaev, *Torsion invariants of Spin^c-structures on 3-manifolds*, section 1.1.

## Main results

* `FarFloer.Cosmetic.eq_of_hasRootMonodromy_zero`: injectivity.
* `FarFloer.Cosmetic.exists_hasRootMonodromy_steps`: one sign along a sequence.
-/

open scoped Manifold ContDiff Topology Simplicial
open Set Function Manifold AlgebraicTopology FurtherProofs.RationalSurgery.AlgebraicTopology
  SingularSimplex FurtherProofs.RationalSurgery.SpinorCocycle FloerAnalysis
  FloerAnalysis.SpinClass

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

open FurtherProofs.RationalSurgery

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {p : ℕ} {s t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **The monodromy determines the class.** -/
theorem eq_of_hasRootMonodromy_zero (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (o : Manifold.Orientation (𝓡 3) Y) (hp : p ≠ 0)
    (hcard : Manifold3.firstHomologyOrder Y = p) (x : Y)
    (h : ∀ γ : Path x x, HasRootMonodromy he p s t γ 0) : s = t := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) Y
  obtain ⟨θ, hθ⟩ := exists_hasRootMonodromy (he := he) o hp hcard s t x
  obtain ⟨u, hu, v, hv, hsu, htv, -⟩ := h (Path.refl x)
  obtain ⟨η, hη, -⟩ := (h (Path.refl x)).isRootMonodromy o hsu htv
  -- modulo `p` the primitive vanishes on the loops
  have hc : singularCoboundary ℤ Y (ZMod p) 1 (fun σ => (η σ : ZMod p)) = 0 := funext fun σ => by
    rw [show (fun σ => (η σ : ZMod p)) = fun σ => Int.castAddHom (ZMod p) (η σ) from rfl,
      singularCoboundary_comp_addMonoidHom, hη]
    simp
  let φ : SingularCochain.oneCocycles Y (ZMod p) :=
    ⟨_, (singularCocycles_one_eq ℤ Y (ZMod p)).le (mem_singularCocycles_iff.2 hc)⟩
  have hloop : ∀ γ : Path x x, (η (ofPath γ) : ZMod p) = 0 := fun γ => by
    have h1 : HasRootMonodromy he p s t γ (η (ofPath γ) : ZMod p) :=
      ⟨u, hu, v, hv, hsu, htv, η, hη, rfl⟩
    exact h1.eq hY o (h γ)
  obtain ⟨ψ, hψ⟩ := SingularCochain.mem_oneCoboundaries_of_loopHom_eq_zero x φ <| by
    refine AddMonoidHom.ext fun q => ?_
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath q.toMul)
    show SingularCochain.pathValue φ (FundamentalGroup.toPath q.toMul) = 0
    rw [← hγ, SingularCochain.pathValue_mk]
    exact hloop γ
  -- the primitive less the coboundary of an integral lift is divisible
  let ψt : singularCochain Y ℤ 0 := fun v => (ψ v).cast
  have hdiv : ∀ σ, (p : ℤ) ∣ η σ - singularCoboundary ℤ Y ℤ 0 ψt σ := fun σ => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h0 := hψ σ
    simp only [φ] at h0
    simp only [singularCoboundary_zero_apply, ψt, Int.cast_sub, ZMod.intCast_zmod_cast]
    rw [h0, sub_self]
  let η' : singularCochain Y ℤ 1 := fun σ => (η σ - singularCoboundary ℤ Y ℤ 0 ψt σ) / (p : ℤ)
  have hη' : (p : ℤ) • η' = η - singularCoboundary ℤ Y ℤ 0 ψt :=
    funext fun σ => Int.mul_ediv_cancel' (hdiv σ)
  have hcob : cochain (fieldMap he u hu) - cochain (fieldMap he v hv) ∈
      singularCoboundariesB ℤ Y ℤ 2 := by
    refine mem_singularCoboundaries_succ_iff.2 ⟨η', funext fun σ => ?_⟩
    have e := congrFun (congrArg (singularCoboundary ℤ Y ℤ 1) hη') σ
    rw [map_zsmul, map_sub, singularCoboundary_sq_apply, sub_zero, hη] at e
    simp only [Pi.smul_apply, smul_eq_mul] at e
    exact mul_left_cancel₀ (Int.natCast_ne_zero.2 hp) e
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o
    (finrank_euclideanSpace_fin (n := 3))
  obtain ⟨a, ha⟩ := exists_singularChainBoundary_eq_capChain_sub_left 1 2 3 rfl hcob μ
    hμ.boundary_eq_zero
  rw [← hsu, ← htv]
  exact mk_eq_mk_of_capChain_sub_mem he hu hv hμ ⟨a, ha⟩

/-- Distinct classes differ along a loop that detects all characters. -/
theorem eq_of_hasRootMonodromy_zero_of_generator
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (o : Manifold.Orientation (𝓡 3) Y)
    (hp : p ≠ 0) (hcard : Manifold3.firstHomologyOrder Y = p) {x : Y} {γ : Path x x}
    (hγ : ∀ θ : Additive (FundamentalGroup Y x) →+ ZMod p,
      θ (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = 0 → θ = 0)
    (h : HasRootMonodromy he p s t γ 0) : s = t := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  obtain ⟨θ, hθ⟩ := exists_hasRootMonodromy (he := he) o hp hcard s t x
  obtain rfl := hγ θ ((hθ γ).eq hY o h)
  exact eq_of_hasRootMonodromy_zero hY o hp hcard x fun δ => hθ δ

/-- **One sign along a sequence.**  If the steps of a sequence of `p` distinct classes have
monodromy `1` or `-1` along a generating loop, then all of them have one of the two, and so has
the step from the last class to the first. -/
theorem exists_hasRootMonodromy_steps (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (o : Manifold.Orientation (𝓡 3) Y) (hp : p ≠ 0)
    (hcard : Manifold3.firstHomologyOrder Y = p) {x : Y} {γ : Path x x}
    (hγ : ∀ θ : Additive (FundamentalGroup Y x) →+ ZMod p,
      θ (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = 0 → θ = 0)
    {f : ZMod p → Manifold.VectorFieldClass (𝓡 3) Y} (hf : Injective f) (i₀ : ZMod p)
    (h : ∀ j : ℕ, j + 1 < p → HasRootMonodromy he p (f (i₀ + (j + 1 : ℕ))) (f (i₀ + j)) γ 1 ∨
      HasRootMonodromy he p (f (i₀ + (j + 1 : ℕ))) (f (i₀ + j)) γ (-1)) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
      ∀ i, HasRootMonodromy he p (f (i + 1)) (f i) γ ε := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  rcases Nat.lt_or_ge p 2 with hp1 | hp2
  · obtain rfl : p = 1 := by omega
    exact ⟨1, Or.inl rfl, fun i => by
      rw [Subsingleton.elim (i + 1) i, Subsingleton.elim (1 : ZMod 1) 0]
      exact hasRootMonodromy_self _ _ γ⟩
  let g : ℕ → Manifold.VectorFieldClass (𝓡 3) Y := fun j => f (i₀ + j)
  obtain ⟨ε, hε, h0⟩ : ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
      HasRootMonodromy he p (g 1) (g 0) γ ε :=
    (h 0 (by omega)).elim (fun H => ⟨1, Or.inl rfl, H⟩) fun H => ⟨-1, Or.inr rfl, H⟩
  have hne : ∀ j, j + 2 < p → g (j + 2) ≠ g j := fun j hj e => by
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      have e' := hf e
      simp only [add_right_inj, Nat.cast_add] at e'
      simpa using e'
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h2)
    omega
  have hall : ∀ j, j + 1 < p → HasRootMonodromy he p (g (j + 1)) (g j) γ ε := by
    intro j
    induction j with
    | zero => exact fun _ => h0
    | succ j ih =>
      intro hj
      have H := ih (by omega)
      rcases h (j + 1) hj with H' | H' <;> rcases hε with rfl | rfl
      · exact H'
      · refine absurd ?_ (hne j (by omega))
        refine eq_of_hasRootMonodromy_zero_of_generator (he := he) hY o hp hcard hγ ?_
        simpa [g, add_assoc, one_add_one_eq_two] using H'.add o H
      · refine absurd ?_ (hne j (by omega))
        refine eq_of_hasRootMonodromy_zero_of_generator (he := he) hY o hp hcard hγ ?_
        simpa [g, add_assoc, one_add_one_eq_two] using H'.add o H
      · exact H'
  have hsum : ∀ j, j < p → HasRootMonodromy he p (g j) (g 0) γ ((j : ZMod p) * ε) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa using hasRootMonodromy_self p (g 0) γ
    | succ j ih =>
      intro hj
      have := (hall j hj).add o (ih (by omega))
      rwa [show ε + (j : ZMod p) * ε = ((j + 1 : ℕ) : ZMod p) * ε by push_cast; ring] at this
  refine ⟨ε, hε, fun i => ?_⟩
  have : NeZero p := ⟨hp⟩
  set j := (i - i₀).val with hj
  have hi : i = i₀ + (j : ZMod p) := by simp [hj]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt (ZMod.val_lt (i - i₀))) with hlt | heq
  · have := hall j hlt
    simp only [g] at this
    rwa [Nat.cast_add, Nat.cast_one, ← add_assoc, ← hi] at this
  · -- the step which closes the cycle
    have hlast := (hsum j (by omega)).symm
    have e1 : i + 1 = i₀ + ((0 : ℕ) : ZMod p) := by
      rw [hi, add_assoc, ← Nat.cast_add_one, show j + 1 = p from heq]
      simp
    have e2 : -((j : ZMod p) * ε) = ε := by
      have : ((j + 1 : ℕ) : ZMod p) = 0 := by rw [show j + 1 = p from heq]; simp
      push_cast at this
      linear_combination -ε * this
    rw [e2] at hlast
    simp only [g] at hlast
    rwa [← e1, ← hi] at hlast

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
