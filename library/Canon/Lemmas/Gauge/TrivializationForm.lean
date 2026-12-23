/-
The connection of a trivialisation of a smooth principal bundle.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Lemmas.Gauge.MaurerCartanSmooth
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# The connection of a trivialisation of a smooth principal bundle

Let `Q` be a smooth principal `G`-bundle and `τ : Q.E → G` a smooth map with
`τ (x · g) = τ x * g`, the group coordinate of a global trivialisation.  The pullback of the
Maurer–Cartan form of `G` by `τ` is a connection on `Q`, its pullback by a map on which `τ` is
constant vanishes, and it is the only connection whose pullback by a smooth section `s` with
`τ ∘ s = 1` vanishes.

## Main definitions and results

* `PrincipalBundle.trivializationForm I IQ τ`: the pullback `τ^*θ` of the Maurer–Cartan form.
* `PrincipalBundle.isConnection_trivializationForm`: it is a connection.
* `PrincipalBundle.trivializationForm_mfderiv_eq_zero`: its pullback by a map on which `τ` is
  constant is zero.
* `PrincipalBundle.eq_trivializationForm`: a connection whose pullback by a smooth section `s`
  with `τ ∘ s = 1` is zero is `τ^*θ`.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace PrincipalBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type*} [TopologicalSpace HQ]
  (IQ : ModelWithCorners ℝ EQ HQ) {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] {Q : PrincipalBundle.{u} G B} [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E]

omit [LieGroup I ∞ G] [IsManifold IQ ∞ Q.E] in
/-- The pullback `τ^*θ` of the left Maurer–Cartan form `θ` of the group by a map `τ` from the
total space of a principal bundle to the group: at a point `x` it is the derivative at `x` of
`y ↦ (τ x)⁻¹ * τ y`, a map that sends `x` to `1`. -/
def trivializationForm (τ : Q.E → G) (x : Q.E) :
    TangentSpace IQ x →L[ℝ] GroupLieAlgebra I G :=
  mfderiv IQ I (fun y : Q.E ↦ (τ x)⁻¹ * τ y) x

variable {I IQ}

omit [LieGroup I ∞ G] [IsManifold IQ ∞ Q.E] in
/-- The value of a family of linear maps on the tangent spaces does not change when the point is
replaced by an equal one. -/
theorem form_apply_congr (Θ : ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G)
    {p q : Q.E} (h : p = q) (c : EQ) : Θ p c = Θ q c := by
  subst h
  rfl

omit [IsManifold IQ ∞ Q.E] in
/-- The form `τ^*θ` of a smooth map `τ` is the Maurer–Cartan form on the derivative of `τ`. -/
theorem trivializationForm_apply {τ : Q.E → G} (hτ : ContMDiff IQ I ∞ τ) (x : Q.E)
    (v : TangentSpace IQ x) :
    trivializationForm I IQ τ x v =
      mfderiv I I (fun h : G ↦ (τ x)⁻¹ * h) (τ x) (mfderiv IQ I τ x v) :=
  mfderiv_comp_apply_of_eq (g := fun h : G ↦ (τ x)⁻¹ * h) (f := τ) x
    ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp))
    (hτ.mdifferentiableAt (by simp)) rfl v

variable (hQ : Q.IsSmooth IB I IQ) {τ : Q.E → G}

include hQ in
/-- The pullback `τ^*θ` of the Maurer–Cartan form by a smooth map `τ` from the total space of a
smooth principal bundle to the group with `τ (x · g) = τ x * g` is a connection. -/
theorem isConnection_trivializationForm (hτ : ContMDiff IQ I ∞ τ)
    (hτg : ∀ (g : G) (x : Q.E), τ (op g • x) = τ x * g) :
    Q.IsConnection I IQ hQ (trivializationForm I IQ τ) := by
  have hF : ∀ x : Q.E, MDifferentiable IQ I (fun y : Q.E ↦ (τ x)⁻¹ * τ y) := fun x ↦
    (contMDiff_const.mul hτ).mdifferentiable (by simp)
  refine ⟨?_, fun g p v ↦ ?_, fun p ξ ↦ ?_⟩
  · exact ((LieGroup.contMDiff_maurerCartan I).comp (hτ.contMDiff_tangentMap le_rfl)).congr
      fun v ↦ trivializationForm_apply hτ v.1 v.2
  · have hg : MDifferentiable IQ IQ (fun q : Q.E ↦ op g • q) :=
      (hQ.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)
    have hc : ContMDiff I I ∞ (fun h : G ↦ g⁻¹ * h * g⁻¹⁻¹) :=
      (contMDiff_const.mul contMDiff_id).mul contMDiff_const
    have e1 := mfderiv_comp_apply_of_eq (g := fun y : Q.E ↦ (τ (op g • p))⁻¹ * τ y)
      (f := fun q : Q.E ↦ op g • q) p (hF (op g • p) (op g • p)) (hg p) rfl v
    have e2 := mfderiv_comp_apply_of_eq (g := fun h : G ↦ g⁻¹ * h * g⁻¹⁻¹)
      (f := fun y : Q.E ↦ (τ p)⁻¹ * τ y) p (hc.mdifferentiableAt (by simp)) (hF p p)
      (inv_mul_cancel (τ p)) v
    have e3 : ((fun y : Q.E ↦ (τ (op g • p))⁻¹ * τ y) ∘ fun q : Q.E ↦ op g • q) =
        (fun h : G ↦ g⁻¹ * h * g⁻¹⁻¹) ∘ fun y : Q.E ↦ (τ p)⁻¹ * τ y := by
      funext y
      simp only [Function.comp_apply, hτg, mul_inv_rev, inv_inv, mul_assoc]
    rw [e3] at e1
    exact e1.symm.trans e2
  · have ho : MDifferentiable I IQ (fun a : G ↦ op a • p) :=
      (hQ.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
    have e1 := mfderiv_comp_apply_of_eq (g := fun y : Q.E ↦ (τ p)⁻¹ * τ y)
      (f := fun a : G ↦ op a • p) 1 (hF p p) (ho 1) (by simp) ξ
    have e3 : ((fun y : Q.E ↦ (τ p)⁻¹ * τ y) ∘ fun a : G ↦ op a • p) = id := by
      funext a
      simp only [Function.comp_apply, hτg, inv_mul_cancel_left, id_eq]
    rw [e3, mfderiv_id] at e1
    exact e1.symm

omit [IsManifold IB ∞ B] [IsManifold IQ ∞ Q.E] in
/-- The pullback of the form `τ^*θ` by a differentiable map `s` into the total space on which
`τ` is constant is zero. -/
theorem trivializationForm_mfderiv_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {N : Type*} [TopologicalSpace N]
    [ChartedSpace K N] (hτ : ContMDiff IQ I ∞ τ) {s : N → Q.E} {c : G} (hs : ∀ n, τ (s n) = c)
    {n : N} (hsn : MDifferentiableAt J IQ s n) (v : TangentSpace J n) :
    trivializationForm I IQ τ (s n) (mfderiv J IQ s n v) = 0 := by
  have hF : MDifferentiable IQ I (fun y : Q.E ↦ (τ (s n))⁻¹ * τ y) :=
    (contMDiff_const.mul hτ).mdifferentiable (by simp)
  have e1 := mfderiv_comp_apply_of_eq (g := fun y : Q.E ↦ (τ (s n))⁻¹ * τ y) (f := s) n
    (hF (s n)) hsn rfl v
  have e3 : ((fun y : Q.E ↦ (τ (s n))⁻¹ * τ y) ∘ s) = fun _ ↦ (1 : G) := by
    funext m
    simp only [Function.comp_apply, hs, inv_mul_cancel]
  rw [e3, mfderiv_const] at e1
  exact e1.symm

include hQ in
/-- On a smooth principal bundle with a smooth map `τ` to the group, `τ (x · g) = τ x * g`, and a
smooth section `s` with `τ ∘ s = 1`, a connection whose pullback by `s` is zero is the form
`τ^*θ`.  Every point is `x = s (π x) · τ x`, so a tangent vector at `x` is the sum of the
translate by `τ x` of a vector tangent to the section and of a vertical vector, and the
connection is known on both. -/
theorem eq_trivializationForm (hτ : ContMDiff IQ I ∞ τ)
    (hτg : ∀ (g : G) (x : Q.E), τ (op g • x) = τ x * g)
    {Θ : ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G} (hΘ : Q.IsConnection I IQ hQ Θ)
    {s : B → Q.E} (hs : ContMDiff IB IQ ∞ s) (hsec : ∀ b, Q.proj (s b) = b)
    (hτs : ∀ b, τ (s b) = 1)
    (h0 : ∀ (b : B) (v : TangentSpace IB b), Θ (s b) (mfderiv IB IQ s b v) = 0) :
    Θ = trivializationForm I IQ τ := by
  funext x
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hx : ∀ y : Q.E, op (τ y) • s (Q.proj y) = y := by
    intro y
    obtain ⟨g, hg⟩ := Q.exists_smul_eq (p := op (τ y) • s (Q.proj y)) (q := y)
      (by rw [Q.proj_smul, hsec])
    have h1 : τ y = τ y * g := by
      conv_lhs => rw [← hg]
      rw [hτg, hτg, hτs, one_mul]
    rw [mul_eq_left.1 h1.symm, op_one, one_smul] at hg
    exact hg
  have hA : ContMDiff (IQ.prod I) IQ ∞ (fun z : Q.E × G ↦ op z.2 • z.1) := hQ.contMDiff_smul
  have hsπ : ContMDiff IQ IQ ∞ (fun y : Q.E ↦ s (Q.proj y)) := hs.comp hQ.contMDiff_proj
  have hψ : ContMDiff IQ (IQ.prod I) ∞ (fun y : Q.E ↦ (s (Q.proj y), τ y)) := hsπ.prodMk hτ
  have hid : ((fun z : Q.E × G ↦ op z.2 • z.1) ∘ fun y : Q.E ↦ (s (Q.proj y), τ y)) = id :=
    funext hx
  -- the vector `v` as the derivative of the action at `(s (π x), τ x)`
  have e1 := mfderiv_comp_apply_of_eq (g := fun z : Q.E × G ↦ op z.2 • z.1)
    (f := fun y : Q.E ↦ (s (Q.proj y), τ y)) x (hA.mdifferentiableAt (by simp))
    (hψ.mdifferentiableAt (by simp)) rfl v
  rw [hid, mfderiv_id] at e1
  have e2 : mfderiv IQ (IQ.prod I) (fun y : Q.E ↦ (s (Q.proj y), τ y)) x v =
      ((mfderiv IQ IQ (fun y : Q.E ↦ s (Q.proj y)) x v : EQ), (mfderiv IQ I τ x v : E)) := by
    rw [mfderiv_prodMk (hsπ.mdifferentiableAt (by simp)) (hτ.mdifferentiableAt (by simp))]
    rfl
  have e3 := mfderiv_prod_eq_add_apply (I := IQ) (I' := I) (I'' := IQ)
    (f := fun z : Q.E × G ↦ op z.2 • z.1) (p := (s (Q.proj x), τ x))
    (v := ((mfderiv IQ IQ (fun y : Q.E ↦ s (Q.proj y)) x v : EQ), (mfderiv IQ I τ x v : E)))
    (hA.mdifferentiableAt (by simp))
  let L : EQ →L[ℝ] E := Θ x
  -- the first summand: the translate of a vector tangent to the section
  have t1 : L (mfderiv IQ IQ (fun z : Q.E ↦ op (τ x) • z) (s (Q.proj x))
      (mfderiv IQ IQ (fun y : Q.E ↦ s (Q.proj y)) x v : EQ) : EQ) = 0 := by
    have a1 := hΘ.equivariant (τ x) (s (Q.proj x))
      (mfderiv IQ IQ (fun y : Q.E ↦ s (Q.proj y)) x v : EQ)
    have a2 := mfderiv_comp_apply_of_eq (g := s) (f := Q.proj) x
      (hs.mdifferentiableAt (by simp)) (hQ.contMDiff_proj.mdifferentiableAt (by simp)) rfl v
    have a3 : Θ (s (Q.proj x)) (mfderiv IQ IQ (fun y : Q.E ↦ s (Q.proj y)) x v : EQ) = 0 :=
      (congrArg (fun c : EQ ↦ Θ (s (Q.proj x)) c) a2).trans (h0 (Q.proj x) _)
    exact (form_apply_congr Θ (hx x).symm _).trans (a1.trans
      ((congrArg (fun c : E ↦ LieGroup.adjoint I G (τ x)⁻¹ c) a3).trans
        (map_zero (LieGroup.adjoint I G (τ x)⁻¹))))
  -- the second summand: a vertical vector
  have t2 : L (mfderiv I IQ (fun z : G ↦ op z • s (Q.proj x)) (τ x)
      (mfderiv IQ I τ x v : E) : EQ) = trivializationForm I IQ τ x v := by
    have b1 : (fun z : G ↦ op z • s (Q.proj x)) =
        (fun a : G ↦ op a • x) ∘ fun z : G ↦ (τ x)⁻¹ * z := by
      funext z
      show op z • s (Q.proj x) = op ((τ x)⁻¹ * z) • x
      rw [show op ((τ x)⁻¹ * z) • x = op ((τ x)⁻¹ * z) • (op (τ x) • s (Q.proj x)) from
        congrArg _ (hx x).symm, smul_smul, ← op_mul, mul_inv_cancel_left]
    have b2 := mfderiv_comp_apply_of_eq (g := fun a : G ↦ op a • x)
      (f := fun z : G ↦ (τ x)⁻¹ * z) (τ x)
      ((hQ.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
        (by simp))
      ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp))
      (inv_mul_cancel (τ x)) (mfderiv IQ I τ x v : E)
    rw [← b1] at b2
    rw [trivializationForm_apply hτ]
    exact (congrArg (fun c : EQ ↦ L c) b2).trans (hΘ.vertical x _)
  have e4 : L v = L (mfderiv IQ IQ (fun z : Q.E ↦ op (τ x) • z) (s (Q.proj x))
      (mfderiv IQ IQ (fun y : Q.E ↦ s (Q.proj y)) x v : EQ) : EQ) +
        L (mfderiv I IQ (fun z : G ↦ op z • s (Q.proj x)) (τ x)
          (mfderiv IQ I τ x v : E) : EQ) :=
    (congrArg (fun c : EQ ↦ L c) ((e1.trans (congrArg _ e2)).trans e3)).trans (map_add L _ _)
  exact e4.trans ((congrArg₂ (· + ·) t1 t2).trans (zero_add _))

end PrincipalBundle
