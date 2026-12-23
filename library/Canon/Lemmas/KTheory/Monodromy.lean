import Canon.AlgebraicTopology.KTheory.Reduced
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Complex.Basic

/-!
# Monodromy of bundles round a loop of specializations

Along a specialization of points `y ⤳ x` a complex vector bundle identifies the fibre at `x` with
the fibre at `y`. Round a square `p ⤳ a`, `p ⤳ b`, `q ⤳ b`, `q ⤳ a` this gives an automorphism of
the fibre at `a`, whose determinant is additive on Whitney sums and so is defined on K-theory. On
the pseudo-circle, the space of four points with such a square, it tells bundles of the same rank
apart.

## Main definitions

* `KTheory.Monodromy.transport`: the isomorphism of fibres along a specialization.
* `KTheory.Monodromy.kLoopDet`: the determinant round a square, on K-theory.
* `KTheory.PseudoCircle`, `KTheory.PseudoCircle.twisted`: the pseudo-circle and its line bundles.
-/

noncomputable section

open Bundle Topology

namespace KTheory.Monodromy

variable {X : Type} [TopologicalSpace X]

/-- The fibres of a complex vector bundle are finite-dimensional. -/
theorem finite_fibre (ξ : ComplexVectorBundle X) (x : X) : FiniteDimensional ℂ (ξ.E x) := by
  obtain ⟨F, i₁, i₂, i₃, U, φ, ψ, -, hx, h₁, -, -, -⟩ := ξ.locallyTrivial x
  exact FiniteDimensional.of_injective (φ x)
    (Function.LeftInverse.injective fun v => h₁ x hx v)

/-- Along a specialization `y ⤳ x` exactly one vector over `y` specializes to each vector over
`x`, and it depends linearly and bijectively on that vector. -/
theorem exists_transport (ξ : ComplexVectorBundle X) {x y : X} (h : y ⤳ x) :
    ∃ T : ξ.E x ≃ₗ[ℂ] ξ.E y, ∀ v w,
      (⟨y, w⟩ : TotalSpace ℂ ξ.E) ⤳ ⟨x, v⟩ ↔ w = T v := by
  obtain ⟨F, i₁, i₂, i₃, U, φ, ψ, hU, hx, h₁, h₂, c, c'⟩ := ξ.locallyTrivial x
  have hy : y ∈ U := h.mem_open hU hx
  refine ⟨LinearEquiv.ofLinearMap (ψ y ∘ₗ φ x) (ψ x ∘ₗ φ y)
    (LinearMap.ext fun w => by simp [h₁ y hy, h₂ x hx])
    (LinearMap.ext fun v => by simp [h₁ x hx, h₂ y hy]), fun v w => ⟨fun hs => ?_, ?_⟩⟩
  · have hm := hs.map_of_continuousAt
      (c.continuousAt ((hU.preimage ξ.continuous_proj).mem_nhds hx))
    show w = ψ y (φ x v)
    rw [← (specializes_prod.1 hm).2.eq]
    exact (h₁ y hy w).symm
  · rintro rfl
    have hs : (y, φ x v) ⤳ (x, φ x v) := h.prod specializes_rfl
    have hm := hs.map_of_continuousAt
      (c'.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩))
    simp only [h₁ x hx] at hm
    exact hm

/-- The isomorphism of fibres along a specialization. -/
def transport (ξ : ComplexVectorBundle X) {x y : X} (h : y ⤳ x) : ξ.E x ≃ₗ[ℂ] ξ.E y :=
  (exists_transport ξ h).choose

/-- A vector specializes to `v` exactly when it is the transport of `v`. -/
theorem specializes_iff (ξ : ComplexVectorBundle X) {x y : X} (h : y ⤳ x) (v : ξ.E x)
    (w : ξ.E y) : (⟨y, w⟩ : TotalSpace ℂ ξ.E) ⤳ ⟨x, v⟩ ↔ w = transport ξ h v :=
  (exists_transport ξ h).choose_spec v w

/-- The transport of a vector specializes to it. -/
theorem transport_specializes (ξ : ComplexVectorBundle X) {x y : X} (h : y ⤳ x) (v : ξ.E x) :
    (⟨y, transport ξ h v⟩ : TotalSpace ℂ ξ.E) ⤳ ⟨x, v⟩ :=
  (specializes_iff ξ h v _).2 rfl

/-- Transport commutes with maps of bundles. -/
theorem transport_natural {ξ η : ComplexVectorBundle X} (g : ∀ z, ξ.E z → η.E z)
    (hg : Continuous fun p : TotalSpace ℂ ξ.E => (⟨p.proj, g p.proj p.snd⟩ : TotalSpace ℂ η.E))
    {x y : X} (h : y ⤳ x) (v : ξ.E x) :
    g y (transport ξ h v) = transport η h (g x v) :=
  (specializes_iff η h _ _).1 ((transport_specializes ξ h v).map hg)

/-- Transport in a Whitney sum is componentwise. -/
theorem transport_whitneySum (ξ η : ComplexVectorBundle X) {x y : X} (h : y ⤳ x) :
    transport (ξ.whitneySum η) h = (transport ξ h).prodCongr (transport η h) := by
  refine LinearEquiv.ext fun v => ?_
  have hi : IsInducing fun p : TotalSpace ℂ (fun x => ξ.E x × η.E x) =>
      ((⟨p.1, p.2.1⟩ : TotalSpace ℂ ξ.E), (⟨p.1, p.2.2⟩ : TotalSpace ℂ η.E)) :=
    IsInducing.induced _
  refine ((specializes_iff (ξ.whitneySum η) h v _).1 ?_).symm
  exact hi.specializes_iff.1
    ((transport_specializes ξ h v.1).prod (transport_specializes η h v.2))

/-- Transport in a pullback is transport along the image. -/
theorem transport_pullback {W : Type} [TopologicalSpace W] (f : C(W, X))
    (ξ : ComplexVectorBundle X) {x y : W} (h : y ⤳ x) (v : ξ.E (f x)) :
    transport (ComplexVectorBundle.pullback f ξ) h v = transport ξ (h.map f.continuous) v := by
  have hi : IsInducing fun p : TotalSpace ℂ (ComplexVectorBundle.pullback f ξ).E =>
      (p.proj, (⟨f p.proj, p.snd⟩ : TotalSpace ℂ ξ.E)) := IsInducing.induced _
  refine ((specializes_iff (ComplexVectorBundle.pullback f ξ) h v _).1 ?_).symm
  exact hi.specializes_iff.1 (h.prod (transport_specializes ξ (h.map f.continuous) v))

/-- Transport in a trivial bundle keeps the coordinates. -/
theorem transport_trivial (n : ℕ) {x y : X} (h : y ⤳ x) (v : Fin n → ℂ) :
    transport (ComplexVectorBundle.trivial n : ComplexVectorBundle X) h v = v := by
  have hi : IsInducing fun p : TotalSpace ℂ (ComplexVectorBundle.trivial n :
      ComplexVectorBundle X).E => (p.proj, (p.snd : Fin n → ℂ)) :=
    (Trivial.isInducing_toProd X (Fin n → ℂ)).comp (IsInducing.induced
      fun p : TotalSpace ℂ (ComplexVectorBundle.trivial n : ComplexVectorBundle X).E =>
        (⟨p.1, p.2⟩ : TotalSpace (Fin n → ℂ) (Trivial X (Fin n → ℂ))))
  exact ((specializes_iff _ h v _).1 (hi.specializes_iff.1 (h.prod specializes_rfl))).symm

variable {a b p q : X} (pa : p ⤳ a) (pb : p ⤳ b) (qb : q ⤳ b) (qa : q ⤳ a)

/-- The automorphism of the fibre at `a` round the square. -/
def loop (ξ : ComplexVectorBundle X) : ξ.E a ≃ₗ[ℂ] ξ.E a :=
  ((transport ξ pa).trans (transport ξ pb).symm).trans
    ((transport ξ qb).trans (transport ξ qa).symm)

/-- The determinant round the square. -/
def loopDet (ξ : ComplexVectorBundle X) : ℂ :=
  LinearMap.det (loop pa pb qb qa ξ).toLinearMap

/-- The determinant round a square is invariant under isomorphism. -/
theorem loopDet_eq_of_isomorphic {ξ η : ComplexVectorBundle X} (h : ξ.Isomorphic η) :
    loopDet pa pb qb qa ξ = loopDet pa pb qb qa η := by
  obtain ⟨g, hg, -⟩ := h
  have key : ∀ {x y : X} (s : y ⤳ x) (v : ξ.E x),
      g y (transport ξ s v) = transport η s (g x v) :=
    fun s v => transport_natural (fun z => g z) hg s v
  have key' : ∀ {x y : X} (s : y ⤳ x) (w : ξ.E y),
      g x ((transport ξ s).symm w) = (transport η s).symm (g y w) := fun s w => by
    rw [LinearEquiv.eq_symm_apply, ← key, LinearEquiv.apply_symm_apply]
  have hc : (loop pa pb qb qa η).toLinearMap =
      (g a).toLinearMap ∘ₗ (loop pa pb qb qa ξ).toLinearMap ∘ₗ (g a).symm.toLinearMap := by
    refine LinearMap.ext fun v => ?_
    simp only [loop, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply, key',
      key, LinearEquiv.apply_symm_apply]
  rw [loopDet, loopDet, hc]
  exact (LinearMap.det_conj _ (g a)).symm

/-- The determinant round a square is multiplicative on Whitney sums. -/
theorem loopDet_whitneySum (ξ η : ComplexVectorBundle X) :
    loopDet pa pb qb qa (ξ.whitneySum η) =
      loopDet pa pb qb qa ξ * loopDet pa pb qb qa η := by
  have := finite_fibre ξ a
  have := finite_fibre η a
  have hc : (loop pa pb qb qa (ξ.whitneySum η)).toLinearMap =
      (loop pa pb qb qa ξ).toLinearMap.prodMap (loop pa pb qb qa η).toLinearMap := by
    refine LinearMap.ext fun v => ?_
    simp only [loop, transport_whitneySum]
    rfl
  exact (congrArg LinearMap.det hc).trans (LinearMap.det_prodMap _ _)

/-- The determinant round a square in a trivial bundle is one. -/
theorem loopDet_trivial (n : ℕ) :
    loopDet pa pb qb qa (ComplexVectorBundle.trivial n : ComplexVectorBundle X) = 1 := by
  have hs : ∀ {x y : X} (s : y ⤳ x) (v : Fin n → ℂ),
      (transport (ComplexVectorBundle.trivial n : ComplexVectorBundle X) s).symm v = v :=
    fun s v => (LinearEquiv.symm_apply_eq _).2 (transport_trivial n s v).symm
  have hc : (loop pa pb qb qa (ComplexVectorBundle.trivial n : ComplexVectorBundle X)).toLinearMap =
      LinearMap.id := LinearMap.ext fun v => by
    exact (congrArg (fun z => (transport _ qa).symm (transport _ qb ((transport _ pb).symm z)))
      (transport_trivial n pa v)).trans <| (congrArg (fun z => (transport _ qa).symm
        (transport _ qb z)) (hs pb v)).trans <| (congrArg (fun z => (transport _ qa).symm z)
          (transport_trivial n qb v)).trans (hs qa v)
  exact (congrArg LinearMap.det hc).trans LinearMap.det_id

/-- The determinant round a square in a pullback is the one round the image. -/
theorem loopDet_pullback {W : Type} [TopologicalSpace W] (f : C(W, X))
    (ξ : ComplexVectorBundle X) {a b p q : W} (pa : p ⤳ a) (pb : p ⤳ b) (qb : q ⤳ b)
    (qa : q ⤳ a) :
    loopDet pa pb qb qa (ComplexVectorBundle.pullback f ξ) =
      loopDet (pa.map f.continuous) (pb.map f.continuous) (qb.map f.continuous)
        (qa.map f.continuous) ξ := by
  have hs : ∀ {x y : W} (s : y ⤳ x) (v : ξ.E (f y)),
      (transport (ComplexVectorBundle.pullback f ξ) s).symm v =
        (transport ξ (s.map f.continuous)).symm v := fun s v =>
    (LinearEquiv.symm_apply_eq _).2 (((transport_pullback f ξ s _).trans
      (LinearEquiv.apply_symm_apply _ v)).symm)
  refine congrArg LinearMap.det (LinearMap.ext fun v => ?_)
  exact (congrArg (fun z => (transport _ qa).symm (transport _ qb ((transport _ pb).symm z)))
    (transport_pullback f ξ pa v)).trans <| (congrArg (fun z => (transport _ qa).symm
      (transport _ qb z)) (hs pb _)).trans <| (congrArg (fun z => (transport _ qa).symm z)
        (transport_pullback f ξ qb _)).trans (hs qa _)

/-- The determinant round a square as a map on bundles up to isomorphism. -/
def vectLoopDet : Vect X →+ Additive ℂˣ where
  toFun := Quotient.lift
    (fun ξ => Additive.ofMul (LinearEquiv.det (loop pa pb qb qa ξ))) fun ξ η h =>
      congrArg Additive.ofMul (Units.ext (by
        rw [LinearEquiv.coe_det, LinearEquiv.coe_det]
        exact loopDet_eq_of_isomorphic pa pb qb qa h))
  map_zero' := congrArg Additive.ofMul (Units.ext (by
    rw [LinearEquiv.coe_det]
    exact loopDet_trivial pa pb qb qa 0))
  map_add' u v := Quotient.inductionOn₂ u v fun ξ η => congrArg Additive.ofMul (Units.ext (by
    rw [Units.val_mul, LinearEquiv.coe_det]
    exact (loopDet_whitneySum pa pb qb qa ξ η).trans (congrArg₂ (· * ·)
      (LinearEquiv.coe_det _).symm (LinearEquiv.coe_det _).symm)))

/-- The determinant round a square on K-theory. -/
def kLoopDet : ComplexKTheory X →+ Additive ℂˣ :=
  Algebra.GrothendieckAddGroup.lift (vectLoopDet pa pb qb qa)

/-- On the class of a bundle it is the determinant round the square. -/
theorem kLoopDet_of (ξ : ComplexVectorBundle X) :
    ((Additive.toMul (kLoopDet pa pb qb qa (Algebra.GrothendieckAddGroup.of (Vect.mk ξ))) : ℂˣ) :
      ℂ) = loopDet pa pb qb qa ξ := by
  rw [show kLoopDet pa pb qb qa (Algebra.GrothendieckAddGroup.of (Vect.mk ξ)) =
    vectLoopDet pa pb qb qa (Vect.mk ξ) from DFunLike.congr_fun
      (Algebra.GrothendieckAddGroup.lift.symm_apply_apply (vectLoopDet pa pb qb qa)) _]
  exact LinearEquiv.coe_det _

end KTheory.Monodromy

namespace KTheory

/-- The pseudo-circle: two closed points `a`, `b` and two open points `p`, `q`, each of which
specializes to both closed ones. -/
inductive PseudoCircle : Type
  | a | b | p | q

namespace PseudoCircle

/-- A set is open when with either closed point it contains both open points. -/
instance : TopologicalSpace PseudoCircle where
  IsOpen s := a ∈ s ∨ b ∈ s → p ∈ s ∧ q ∈ s
  isOpen_univ _ := ⟨trivial, trivial⟩
  isOpen_inter s t hs ht h :=
    ⟨⟨(hs (h.imp And.left And.left)).1, (ht (h.imp And.right And.right)).1⟩,
      ⟨(hs (h.imp And.left And.left)).2, (ht (h.imp And.right And.right)).2⟩⟩
  isOpen_sUnion S hS h := by
    rcases h with ⟨s, hs, hx⟩ | ⟨s, hs, hx⟩
    · exact ⟨⟨s, hs, (hS s hs (.inl hx)).1⟩, ⟨s, hs, (hS s hs (.inl hx)).2⟩⟩
    · exact ⟨⟨s, hs, (hS s hs (.inr hx)).1⟩, ⟨s, hs, (hS s hs (.inr hx)).2⟩⟩

/-- The point `p` specializes to `a`. -/
theorem p_specializes_a : p ⤳ a :=
  specializes_iff_forall_open.2 fun _ hs h => (hs (.inl h)).1

/-- The point `p` specializes to `b`. -/
theorem p_specializes_b : p ⤳ b :=
  specializes_iff_forall_open.2 fun _ hs h => (hs (.inr h)).1

/-- The point `q` specializes to `a`. -/
theorem q_specializes_a : q ⤳ a :=
  specializes_iff_forall_open.2 fun _ hs h => (hs (.inl h)).2

/-- The point `q` specializes to `b`. -/
theorem q_specializes_b : q ⤳ b :=
  specializes_iff_forall_open.2 fun _ hs h => (hs (.inr h)).2

instance : ConnectedSpace PseudoCircle where
  toPreconnectedSpace := preconnectedSpace_iff_clopen.2 fun s hs => by
    have e : ∀ {x y : PseudoCircle}, y ⤳ x → (x ∈ s ↔ y ∈ s) := fun h =>
      ⟨h.mem_open hs.isOpen, h.mem_closed hs.isClosed⟩
    have ha := e p_specializes_a
    have hb := e p_specializes_b
    have hq := e q_specializes_a
    by_cases h : p ∈ s
    · refine .inr (Set.eq_univ_of_forall fun x => ?_)
      cases x
      exacts [ha.2 h, hb.2 h, h, hq.1 (ha.2 h)]
    · refine .inl (Set.eq_empty_of_forall_notMem fun x hx => ?_)
      cases x
      exacts [h (ha.1 hx), h (hb.1 hx), h hx, h (ha.1 (hq.2 hx))]
  toNonempty := ⟨a⟩

/-- The open stars of the two closed points. -/
def star : Bool → Set PseudoCircle
  | false => {b}ᶜ
  | true => {a}ᶜ

/-- The stars are open. -/
theorem isOpen_star (i : Bool) : IsOpen (star i) := by
  intro _
  cases i <;> simp [star]

/-- The chart of a point. -/
def chartAt : PseudoCircle → Bool
  | b => true
  | _ => false

/-- Each point lies in the star of its chart. -/
theorem mem_star_chartAt (x : PseudoCircle) : x ∈ star (chartAt x) := by
  cases x <;> simp [star, chartAt]

variable {S : Type} [TopologicalSpace S] [DiscreteTopology S]

/-- The frame of the chart: in the second star it differs from the first one by `u` at `q`. -/
def frame (u : S → ℂˣ) : Bool → PseudoCircle × S → ℂˣ
  | true, (q, s) => u s
  | _, _ => 1

/-- The line bundle over sheets of the pseudo-circle whose gluing at `q` is `u`. -/
def core (u : S → ℂˣ) : VectorBundleCore ℂ (PseudoCircle × S) ℂ Bool where
  baseSet i := star i ×ˢ Set.univ
  isOpen_baseSet i := (isOpen_star i).prod isOpen_univ
  indexAt x := chartAt x.1
  mem_baseSet_at x := ⟨mem_star_chartAt x.1, trivial⟩
  coordChange i j x := ((frame u j x : ℂ) / frame u i x) • ContinuousLinearMap.id ℂ ℂ
  coordChange_self i x _ v := by simp
  continuousOn_coordChange i j := by
    refine fun x hx => ContinuousAt.continuousWithinAt ?_
    have hop : ∀ s : S, IsOpen ({(p, s)} : Set (PseudoCircle × S)) ∧
        IsOpen ({(q, s)} : Set (PseudoCircle × S)) := fun s => by
      constructor <;> rw [← Set.singleton_prod_singleton] <;>
        exact IsOpen.prod (fun h => by simp at h) (isOpen_discrete _)
    rcases eq_or_ne i j with rfl | hij
    · simp only [div_self (Units.ne_zero _)]
      exact continuousAt_const
    obtain ⟨y, s⟩ := x
    have hy : y ∈ star i ∧ y ∈ star j := ⟨hx.1.1, hx.2.1⟩
    cases y
    · exfalso; revert hy; cases i <;> cases j <;> simp [star] at hij ⊢
    · exfalso; revert hy; cases i <;> cases j <;> simp [star] at hij ⊢
    · exact continuousAt_const.congr (Filter.eventuallyEq_of_mem
        ((hop s).1.mem_nhds rfl) fun z hz => by rw [Set.mem_singleton_iff.1 hz])
    · exact continuousAt_const.congr (Filter.eventuallyEq_of_mem
        ((hop s).2.mem_nhds rfl) fun z hz => by rw [Set.mem_singleton_iff.1 hz])
  coordChange_comp i j k x _ v := by
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    congr 1
    field_simp

/-- The twisted line bundle as a complex vector bundle. -/
def twisted (u : S → ℂˣ) : ComplexVectorBundle (PseudoCircle × S) :=
  ComplexVectorBundle.ofVectorBundle ℂ (core u).Fiber

/-- In a twisted bundle, transport is given by the change to a chart containing both points. -/
theorem transport_twisted (u : S → ℂˣ) {x y : PseudoCircle × S} (h : y ⤳ x) (v : ℂ) :
    (show ℂ from Monodromy.transport (twisted u) h v) =
      (frame u (chartAt y.1) y : ℂ) / frame u (chartAt x.1) y * v := by
  have hx : x ∈ (core u).baseSet (chartAt x.1) := (core u).mem_baseSet_at x
  have hy : y ∈ (core u).baseSet (chartAt x.1) :=
    h.mem_open ((core u).isOpen_baseSet _) hx
  set e := (core u).localTriv (chartAt x.1)
  let w : ℂ := (frame u (chartAt y.1) y : ℂ) / frame u (chartAt x.1) y * v
  have hi : IsInducing fun p : TotalSpace ℂ (twisted u).E =>
      (⟨p.1, p.2⟩ : TotalSpace ℂ (core u).Fiber) := IsInducing.induced _
  refine ((Monodromy.specializes_iff (twisted u) h v w).1 ?_).symm
  refine hi.specializes_iff.1 ?_
  have hm := (h.prod (specializes_rfl (x := v))).map_of_continuousAt
    (e.continuousOn_invFun.continuousAt
      (e.open_target.mem_nhds (e.mem_target.2 hx)))
  have hval : ∀ z : PseudoCircle × S, e.invFun (z, v) =
      (⟨z, (core u).coordChange (chartAt x.1) ((core u).indexAt z) z v⟩ :
        TotalSpace ℂ (core u).Fiber) := fun z => rfl
  rw [hval, hval] at hm
  simpa [core, w] using hm

/-- Round the square of a sheet the twisted bundle multiplies by the inverse of its gluing. -/
theorem loopDet_twisted (u : S → ℂˣ) (s : S) :
    Monodromy.loopDet (X := PseudoCircle × S) (a := (a, s)) (b := (b, s)) (p := (p, s))
      (q := (q, s)) (p_specializes_a.prod specializes_rfl) (p_specializes_b.prod specializes_rfl)
      (q_specializes_b.prod specializes_rfl) (q_specializes_a.prod specializes_rfl)
      (twisted u) = (u s : ℂ)⁻¹ := by
  have hc : (Monodromy.loop (X := PseudoCircle × S) (a := (a, s)) (b := (b, s)) (p := (p, s))
      (q := (q, s)) (p_specializes_a.prod specializes_rfl) (p_specializes_b.prod specializes_rfl)
      (q_specializes_b.prod specializes_rfl) (q_specializes_a.prod specializes_rfl)
      (twisted u)).toLinearMap = (u s : ℂ)⁻¹ • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
    have hs : ∀ {x y : PseudoCircle × S} (h : y ⤳ x) (w : ℂ),
        (show ℂ from (Monodromy.transport (twisted u) h).symm w) =
          (frame u (chartAt x.1) y : ℂ) / frame u (chartAt y.1) y * w := fun {x y} h w => by
      have e := transport_twisted u h ((frame u (chartAt x.1) y : ℂ) / frame u (chartAt y.1) y * w)
      have e' : (frame u (chartAt y.1) y : ℂ) / frame u (chartAt x.1) y *
          ((frame u (chartAt x.1) y : ℂ) / frame u (chartAt y.1) y * w) = w := by field_simp
      exact (LinearEquiv.symm_apply_eq _).2 (e.trans e').symm
    refine LinearMap.ext fun v => ?_
    have step : ∀ {x y : PseudoCircle × S} (h : y ⤳ x) (z : ℂ),
        (Monodromy.transport (twisted u) h z) =
          ((frame u (chartAt y.1) y : ℂ) / frame u (chartAt x.1) y * z : ℂ) := transport_twisted u
    refine (congrArg (fun z => (Monodromy.transport (twisted u) _).symm
      (Monodromy.transport (twisted u) _ ((Monodromy.transport (twisted u) _).symm z)))
      (step _ v)).trans ?_
    refine (congrArg (fun z => (Monodromy.transport (twisted u) _).symm
      (Monodromy.transport (twisted u) _ z)) (hs _ _)).trans ?_
    refine (congrArg (fun z => (Monodromy.transport (twisted u) _).symm z) (step _ _)).trans ?_
    refine (hs _ _).trans ?_
    show _ = (u s : ℂ)⁻¹ * (show ℂ from v)
    simp [frame, chartAt]
    exact congrArg (fun z : ℂ => (u s : ℂ)⁻¹ * z) (one_mul (show ℂ from v))
  rw [Monodromy.loopDet]
  refine (congrArg LinearMap.det hc).trans ?_
  refine (LinearMap.det_smul _ (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).trans ?_
  simp

/-- The exchange of two sheets of the pseudo-circle. -/
def swapSheets : C(PseudoCircle × Bool, PseudoCircle × Bool) :=
  (ContinuousMap.id PseudoCircle).prodMap ⟨not, continuous_of_discreteTopology⟩

/-- When the gluings of two sheets are complex conjugate, conjugation of the coordinates is a
continuous map of the twisted bundle over the exchange of the sheets. -/
theorem continuous_conj_swapSheets (u : Bool → ℂˣ)
    (hu : ∀ s, (u (!s) : ℂ) = starRingEnd ℂ (u s : ℂ)) :
    Continuous fun x : TotalSpace ℂ (twisted u).E =>
      (⟨swapSheets x.proj, (starRingEnd ℂ (show ℂ from x.snd) : ℂ)⟩ :
        TotalSpace ℂ (twisted u).E) := by
  have hi : IsInducing fun p : TotalSpace ℂ (twisted u).E =>
      (⟨p.1, p.2⟩ : TotalSpace ℂ (core u).Fiber) := IsInducing.induced _
  refine hi.continuous_iff.2 (continuous_iff_continuousAt.2 fun x => ?_)
  set e := (core u).localTriv (chartAt x.proj.1)
  have hO : IsOpen {z : TotalSpace ℂ (twisted u).E |
      z.proj ∈ (core u).baseSet (chartAt x.proj.1)} :=
    ((core u).isOpen_baseSet _).preimage (twisted u).continuous_proj
  have hmaps : Set.MapsTo (fun z : TotalSpace ℂ (twisted u).E => (⟨z.1, z.2⟩ :
      TotalSpace ℂ (core u).Fiber))
      {z | z.proj ∈ (core u).baseSet (chartAt x.proj.1)} e.source :=
    fun z hz => e.mem_source.2 hz
  have hc := e.continuousOn.comp hi.continuous.continuousOn hmaps
  have hg : Continuous fun y : (PseudoCircle × Bool) × ℂ =>
      (swapSheets y.1, starRingEnd ℂ y.2) :=
    (swapSheets.continuous.comp continuous_fst).prodMk
      (Complex.continuous_conj.comp continuous_snd)
  refine ((e.continuousOn_invFun.comp (hg.comp_continuousOn hc)
    fun z hz => e.mem_target.2 ⟨hz.1, trivial⟩).congr fun z hz => ?_).continuousAt
      (hO.mem_nhds ((core u).mem_baseSet_at x.proj))
  have hf : ∀ i y, (frame u i (swapSheets y) : ℂ) = starRingEnd ℂ (frame u i y : ℂ) := by
    rintro i ⟨y, s⟩
    cases i <;> cases y <;> simp [frame, swapSheets, hu]
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  show starRingEnd ℂ (show ℂ from z.snd) =
    (frame u (chartAt z.proj.1) (swapSheets z.proj) : ℂ) /
        frame u (chartAt x.proj.1) (swapSheets z.proj) *
      starRingEnd ℂ ((frame u (chartAt x.proj.1) z.proj : ℂ) / frame u (chartAt z.proj.1) z.proj *
        (show ℂ from z.snd))
  rw [hf, hf, map_mul, map_div₀]
  have h₁ := (frame u (chartAt x.proj.1) z.proj).ne_zero
  have h₂ := (frame u (chartAt z.proj.1) z.proj).ne_zero
  field_simp

end PseudoCircle

end KTheory

end
