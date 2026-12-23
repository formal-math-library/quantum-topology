/-
The sign of a flat connection over the product cobordism of a link with an arc.
-/
import Canon.Lemmas.InstantonFloer.StandardCylinder
import Canon.Lemmas.FurtherProofs.SingularSigns.ProductCobordism
import Canon.Lemmas.FurtherProofs.SingularSigns.StaticSolutions

/-!
# The sign of a static solution

A flat connection of a link with an arc is a solution over the product cobordism that does not
depend on the time.  If it is non-degenerate and the perturbation has no Hessian there, then its
linearised operator is invertible, for small weights too.  So the border without unknowns and
equations gives an I-orientation, and for it the solution carries each orientation of the flat
connection to itself.

## Main results

* `SingularInstanton.CobordismData.IsProduct.isIsolatedInstanton`: the solution is isolated.
* `SingularInstanton.CobordismData.IsProduct.exists_hasProductSign`: **its sign**.
-/

open scoped Quaternion Topology
open Metric (sphere)
open Set Filter GaugeAnalysis.InstantonChain

noncomputable section

namespace SingularInstanton

open FurtherProofs.Orbifold

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
  {a : AuxData Γ M} {c : CobordismData Γ.linkCylinder a a}

/-- An operator that is a bijection for small weights is framed by the border without unknowns and
equations. -/
theorem SobolevData.IsFraming.of_bijOn {S : SobolevData} {D : PairPath → PairPath}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), BijOn (S.extend D ε) (S.domain D ε) (S.values ε))
    {b : Border PairPath PairPath} (hb : b.m = 0 ∧ b.n = 0) : S.IsFraming D b := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := hb
  refine ⟨⟨fun j => j.elim0, fun i => i.elim0⟩, h.mono fun ε h => ⟨fun j => j.elim0,
    fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0, fun _ _ _ => funext fun i => i.elim0,
    fun f hf y => ?_⟩⟩
  have hs (u : SectionClass) (p : Fin 0 → ℝ) (ψ : Fin 0 → SectionClass) :
      S.extend D ε u + ∑ j, p j • ψ j = S.extend D ε u := by simp
  obtain ⟨u, hu, hu'⟩ := h.surjOn hf
  refine ⟨(u, Fin.elim0), ⟨hu, Prod.ext ((hs u _ _).trans hu') (funext fun i => i.elim0)⟩,
    fun x hx => Prod.ext (h.injOn hx.1 hu ?_) (funext fun i => i.elim0)⟩
  exact (hs _ _ _).symm.trans ((congrArg Prod.fst hx.2).trans hu'.symm)

/-- The star of a path of two-forms without a derivative has none. -/
theorem hasDerivAt_starTwo_smul {G : Gram} {x : ℍ[ℝ]} {β : ℝ → Form} {k : Fin 3}
    (h : ∀ d, HasDerivAt (fun s => β s d x) 0 0) (r : ℝ) :
    HasDerivAt (fun s => starTwo G (r • β s) k x) 0 0 :=
  HasDerivAt.congr_deriv ((HasDerivAt.fun_sum fun (d : Fin 3) (_ : d ∈ Finset.univ) =>
    ((h d).fun_const_smul r).fun_const_smul (G x k d)).fun_const_smul (√(G x).det)⁻¹) (by simp)

/-- Smooth sections with compact support over the cylinder are smooth on the orbifold. -/
theorem AuxData.isOrbifoldSmooth_of_mem (a : AuxData Γ M) {u : PairPath}
    (hu : u ∈ (cylinderData Γ.complement a.metric).testSections) (t : ℝ) :
    IsOrbifoldSmooth Γ.complement a.metric M (u t) := by
  obtain ⟨-, -, hG, -, -, hA, -⟩ := a.isAdmissible
  exact isOrbifoldSmooth_of_mem_testPairs Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter
    (smoothOn_of_isOrbifoldMetric hG) (fun x hx => (posDef_of_isOrbifoldMetric hG hx).det_pos)
    hA.1 ((testSections_cylinderData _ _).subset hu) t

namespace CobordismData.IsProduct

variable (hc : c.IsProduct)
include hc

/-- The slices of the product cobordism are the complement of the link and the arc. -/
theorem complement_eq : c.complement = fun _ => Γ.complement := by
  funext t
  rw [CobordismData.complement, hc.sheet, Γ.sliceComplement_cylinder]

/-- The smooth sections with compact support are those over the cylinder. -/
theorem testSections_eq : (cobordismSpaces c.complement c.metric).testSections =
    (cylinderData Γ.complement a.metric).testSections := by
  simp only [SobolevData.testSections, cobordismSpaces, cylinderData, hc.complement_eq]

/-- The connection between the base points, if these are the model. -/
theorem baseConnection_eq (hM : a.basepoint = M) : c.baseConnection = fun _ => (0, M) := by
  funext t
  simp [CobordismData.baseConnection, reference, hc.model, hM]

/-- If the perturbation has no Hessian at the model, then the linearised operator is that of any
other term without a derivative there, such as zero. -/
theorem cobordismOperator_eq (h0 : ∀ u, IsOrbifoldSmooth Γ.complement a.metric M u → ∀ i,
      ∀ x ∈ Γ.complement,
        HasDerivAt (fun s : ℝ => variation Γ.complement a.perturbation (M + s • u.2) i x) 0 0)
    {u : PairPath} (hu : u ∈ (cobordismSpaces c.complement c.metric).testSections)
    {P : ℝ → Form → Form} (hP : ∀ t k, ∀ x ∈ Γ.complement,
      HasDerivAt (fun s : ℝ => P t (M + s • (u t).2) k x) 0 0) :
    cobordismOperator c.complement c.metric c.perturbation (fun _ => (0, M)) u =
      cobordismOperator c.complement c.metric P (fun _ => (0, M)) u := by
  have h1 := a.isOrbifoldSmooth_of_mem (hc.testSections_eq ▸ hu)
  have hz (B : Form) : variation Γ.complement (fun _ => 0) B = 0 :=
    variation_zero Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter B
  funext t
  refine Prod.ext rfl (funext fun k => indicator_congr fun x hx => congrArg (HAdd.hAdd _) ?_)
  rw [hc.complement_eq] at hx
  have h3 : HasDerivAt (fun s : ℝ => c.perturbation t (M + s • (u t).2) k x) 0 0 := by
    have h2 := hasDerivAt_starTwo_smul (G := a.metric) (k := k) fun d => h0 _ (h1 t) d x hx
    simp only [CobordismData.perturbation, endPerturbation, hc.secondary₁, hc.secondary₀, hz,
      smul_zero, add_zero]
    split_ifs
    · exact h2 _
    · exact h2 _
    · exact hasDerivAt_const _ _
  exact h3.deriv.trans (hP t k x hx).deriv.symm

/-- The linearised operator of the model is a bijection, without a weight and for small weights, if
the perturbation has no Hessian there. -/
theorem bijOn_cobordismOperator (hM : M ∈ configurationSpace Γ.complement a.metric M)
    (h0 : ∀ u, IsOrbifoldSmooth Γ.complement a.metric M u → ∀ i, ∀ x ∈ Γ.complement,
      HasDerivAt (fun s : ℝ => variation Γ.complement a.perturbation (M + s • u.2) i x) 0 0)
    (hi : HasInjectiveHessian Γ.complement a.metric M (fun _ => 0) M) :
    let S := cobordismSpaces c.complement c.metric
    let D := cobordismOperator c.complement c.metric c.perturbation fun _ => (0, M)
    BijOn (S.extend D 0) (S.domain D 0) (S.values 0) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), BijOn (S.extend D ε) (S.domain D ε) (S.values ε) := by
  obtain ⟨-, -, hG, -, -, hA, -⟩ := a.isAdmissible
  have hE : (cobordismSpaces c.complement c.metric).IsEquivalent
      (cobordismSpaces c.complement c.metric) :=
    ⟨rfl, ⟨1, fun _ _ _ => by simp⟩, ⟨1, fun _ _ _ => by simp⟩⟩
  have hz (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4))
      (hp : toQuaternion p.2 ∉ c.complement p.1) :
      valueAt (cobordismOperator c.complement c.metric c.perturbation (fun _ => (0, M)) u) p =
        0 := by
    refine Prod.ext ?_ (funext fun a => ?_) <;> simp [valueAt, cobordismOperator,
      SingularInstanton.restrict, hp]
  have h1 {u : PairPath} (hu : u ∈ (cobordismSpaces c.complement c.metric).testSections) :=
    hc.cobordismOperator_eq h0 hu (P := 0) fun _ _ _ _ => hasDerivAt_const _ _
  simp only [hE.extend_eq (fun u hu => h1 hu) (fun u _ => hz u),
    hE.domain_eq (fun u hu => h1 hu) (fun u _ => hz u)]
  rw [hc.complement_eq, hc.metric]
  exact ⟨FurtherProofs.Orbifold.bijOn_cobordismOperator hG hA hM hi,
    eventually_bijOn_cobordismOperator hG hA hM⟩

/-- A flat model is an isolated solution over the product cobordism, if it is a critical point at
which the perturbation has no Hessian. -/
theorem isIsolatedInstanton (hM : M ∈ criticalSet Γ.complement a.metric M a.perturbation)
    (hF : ∀ k, ∀ x ∈ Γ.complement, curvatureForm M k x = 0)
    (h0 : ∀ u, IsOrbifoldSmooth Γ.complement a.metric M u → ∀ i, ∀ x ∈ Γ.complement,
      HasDerivAt (fun s : ℝ => variation Γ.complement a.perturbation (M + s • u.2) i x) 0 0)
    (hi : HasInjectiveHessian Γ.complement a.metric M (fun _ => 0) M) :
    IsIsolatedInstanton c.complement c.metric c.perturbation c.model M M M M fun _ => (0, M) := by
  refine ⟨isCobordismInstanton_const_flat (fun t => congrFun hc.complement_eq t) _ _
    (fun t x _ => ?_) hF fun t x hx k => ?_, (hc.bijOn_cobordismOperator hM.1 h0 hi).1⟩
  · simp [hc.model]
  · have h1 (k : Fin 3) : variation Γ.complement a.perturbation M k x = 0 := by
      simpa [hF k x hx] using hM.2 k x hx
    have hz : variation Γ.complement (fun _ => 0) M = 0 :=
      variation_zero Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter M
    simp only [CobordismData.perturbation, endPerturbation, hc.secondary₁, hc.secondary₀, hz,
      smul_zero, add_zero]
    split_ifs <;> simp [starTwo, h1]

/-- **The sign of a static solution.**  If the perturbation has no Hessian at the model, then there
is an I-orientation for which the model, as a solution that does not depend on the time, carries the
orientations of the incoming end to those of the outgoing end in the same way as the connection
between the base points. -/
theorem exists_hasProductSign (ha : IsTame Γ.complement a.metric M a.perturbation)
    (hθ : a.basepoint = M) (h0 : ∀ u, IsOrbifoldSmooth Γ.complement a.metric M u → ∀ i,
      ∀ x ∈ Γ.complement,
        HasDerivAt (fun s : ℝ => variation Γ.complement a.perturbation (M + s • u.2) i x) 0 0)
    (hi : HasInjectiveHessian Γ.complement a.metric M (fun _ => 0) M) {J₁ J₀ : TangentField Γ.link}
    (j : AlmostComplexStructure Γ.linkCylinder J₁ J₀) {J' : Gram4}
    (hJ : j.IsOrthogonalPart c J') : ∃ μ ∈ c.orientations, {b | b.m = 0 ∧ b.n = 0} ⊆ μ ∧
      ∀ o₁ ∈ endOrientations a J₁ a.basepoint, ∀ o₀ ∈ endOrientations a J₀ a.basepoint, ∃ s : ℤ,
        c.HasProductSign j (fun _ => (0, M)) {b | b.m = 0 ∧ b.n = 0} o₁ o₀ s ∧
          c.HasProductSign j c.baseConnection μ o₁ o₀ s := by
  obtain ⟨σ₁, h₁, -⟩ := a.exists_hasFramingSigns ha J₁
  obtain ⟨σ₀, h₀, -⟩ := a.exists_hasFramingSigns ha J₀
  obtain ⟨ρ, hρ⟩ := hc.exists_hasBaseSigns ha j hJ h₁ h₀
  have hM : M ∈ configurationSpace Γ.complement a.metric M := by
    simpa only [hθ] using a.isAdmissible.2.2.2.2.2.2
  have hf {b : Border PairPath PairPath} (hb : b.m = 0 ∧ b.n = 0) :
      (cobordismSpaces c.complement c.metric).IsFraming
        (cobordismOperator c.complement c.metric c.perturbation c.baseConnection) b := by
    rw [hc.baseConnection_eq hθ]
    exact .of_bijOn (hc.bijOn_cobordismOperator hM h0 hi).2 hb
  let e : Border PairPath PairPath := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  have he : e.m = 0 ∧ e.n = 0 := ⟨rfl, rfl⟩
  obtain ⟨μ, hμ, heμ⟩ := hρ.exists_mem_orientations (hf he)
  have hμ' {b : Border PairPath PairPath} (hb : b.m = 0 ∧ b.n = 0) : b ∈ μ := by
    obtain ⟨m, n, ψ, Q, N⟩ := b
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := hb
    obtain rfl : ψ = Fin.elim0 := Subsingleton.elim _ _
    obtain rfl : Q = fun _ => Fin.elim0 := funext fun _ => Subsingleton.elim _ _
    obtain rfl : N = 0 := Subsingleton.elim _ _
    exact heμ
  refine ⟨μ, hμ, fun b hb => hμ' hb, fun o₁ ho₁ o₀ ho₀ => ?_⟩
  have hne {J : TangentField Γ.link} {o : Set (Border PairPath PairPath)} {σ}
      (h : (cylinderData Γ.complement a.metric).HasFramingSigns (endOperator Γ.complement a.metric
        a.perturbation (unitField a.metric J.toFun) a.basepoint) σ)
      (ho : o ∈ endOrientations a J a.basepoint) : o.Nonempty := by
    obtain ⟨⟨b, hb, rfl⟩, -⟩ := ho
    exact ⟨b, hb, Int.isUnit_mul_self (h.isUnit hb) ▸ h.hasRelSign hb hb⟩
  obtain ⟨τ₁, hτ₁⟩ := hne h₁ ho₁
  obtain ⟨τ₀, hτ₀⟩ := hne h₀ ho₀
  have key : c.HasProductSign j c.baseConnection μ o₁ o₀ (σ₁ τ₁ * σ₀ τ₀ * ρ e) := by
    intro b hb b₁ hb₁ b₀ hb₀
    obtain ⟨h3, h4⟩ := hρ.eq_of_mem hμ hb heμ
    obtain ⟨h5, h6⟩ := h₁.eq_of_mem ho₁.1 hb₁ hτ₁
    obtain ⟨h7, h8⟩ := h₀.eq_of_mem ho₀.1 hb₀ hτ₀
    rw [hρ.hasTransportSign_iff h3 h5 h7, h4, h6, h8]
  refine ⟨_, fun b hb => ?_, key⟩
  rw [← hc.baseConnection_eq hθ]
  exact key b (hμ' hb)

end CobordismData.IsProduct

end SingularInstanton
