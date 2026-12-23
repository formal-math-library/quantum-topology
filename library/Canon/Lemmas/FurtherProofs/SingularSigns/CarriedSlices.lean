/-
The complex of singular connections on an isomorphic bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.SameFrames
import Canon.Lemmas.FurtherProofs.SingularSigns.Slices

/-!
# The complex of singular connections on an isomorphic bundle

A slice has the instanton complex of a link with an arc, if its bundle is only isomorphic to that of
the singular connections, and its equation and its orientations are theirs along the isomorphism.

## Main definitions

* `FurtherProofs.Orbifold.FloerSlice.IsCarriedFrom`: the slice has the equation.
* `FurtherProofs.Orbifold.FloerSlice.IsCarriedComplexOf`: the slice has the complex.

## Main results

* `FurtherProofs.Orbifold.FloerSlice.IsComplexOf.carry`: carried slices have the complex.
* `FurtherProofs.Orbifold.FloerSlice.IsCarriedFrom.exists_equiv`: **the chain group of a link with
  an arc** is that of the slice.
* `FurtherProofs.Orbifold.IsSphere.exists_isCarriedComplexOf`: **the complex of a link with an
  arc** exists over each slice with an isomorphic bundle.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton

noncomputable section

namespace SingularInstanton

variable {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {f : Form → ℝ} {v : Fin 3 → ℍ[ℝ] → ℝ} {θ : Form}
  {C C' : Type} {cls : Form → C} {σ₀ : Border PairPath PairPath → ℤ}
  {σ : Form → Border PairPath PairPath → ℤ} {ε : Set (ℝ → Form) → ℤ} {n : C → C → ℤ}

/-- The classes may have other names. -/
theorem IsOriented.comp_equiv (h : IsOriented V G A₀ f v θ cls σ₀ σ) (e : C ≃ C') :
    IsOriented V G A₀ f v θ (e ∘ cls) σ₀ σ where
  __ := h
  exists_cls s := by
    obtain ⟨β, hβ, h1⟩ := h.exists_cls (e.symm s)
    exact ⟨β, hβ, e.eq_symm_apply.1 h1⟩
  cls_eq_iff hβ hβ' := e.apply_eq_iff_eq.trans (h.cls_eq_iff hβ hβ')

/-- The classes may have other names. -/
theorem IsCountedBy.comp_equiv (h : IsCountedBy V G A₀ f v cls σ ε n) (e : C ≃ C') :
    IsCountedBy V G A₀ f v (e ∘ cls) σ ε fun s t => n (e.symm s) (e.symm t) := by
  have h1 {s t : C'} {α β : Form} {A : ℝ → Form} : IsIsolated V G A₀ f (e ∘ cls) s t α β A ↔
      IsIsolated V G A₀ f cls (e.symm s) (e.symm t) α β A := by
    simp only [IsIsolated, Function.comp_apply, e.eq_symm_apply]
  have h2 (s t : C') : isolatedOrbits V G A₀ f (e ∘ cls) s t =
      isolatedOrbits V G A₀ f cls (e.symm s) (e.symm t) := by
    simp only [isolatedOrbits, h1]
  exact
    { finite := fun s t => h2 s t ▸ h.finite _ _
      isUnit := fun hO => h.isUnit (h2 _ _ ▸ hO)
      isTrajectorySign_iff := fun hA => h.isTrajectorySign_iff (h1.1 hA)
      eq_sum := fun s t => h2 s t ▸ h.eq_sum _ _ }

end SingularInstanton

namespace FurtherProofs.Orbifold

open InstantonKnot (lineSign)
open OrbifoldSpace

/-- The bundle of the slice `K` is isomorphic to the bundle `F` of singular connections.  The
equation over `K` is that of the function `f` of these connections, and `o` are the orientations of
`K`. -/
structure FloerSlice.IsCarriedFrom (K : FloerSlice) {F : QuaternionBundle K.frame}
    {U : K.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : K.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : K.bundle.IsTurn F U b) (Q : SliceTerm F) (o : (K.datum.withBundle F Q).Signs)
    (V : Set ℍ[ℝ]) (G R : Gram) (A₀ : Form) (r : K.Space → ℍ[ℝ]) (f : Form → ℝ) : Prop where
  isSphere : IsSphere V G A₀ R F r
  isSmoothTerm : Q.IsSmoothTerm
  isTermOf : IsTermOf V R r G A₀ f Q
  function_eq (A) : F.IsConnection A → K.datum.term.function (h.carry A) = Q.function A
  carriesSigns :
    h.CarriesSigns (N := K.datum.withBundle F Q) (P := K.datum.term) function_eq o K.signs

/-- The slice `K` has the complex of singular connections on an isomorphic bundle: the critical
points fall into the classes `cls`, and the signs `σ` of their framings belong to the orientations,
with degrees for which complex linear limits have the degree zero. -/
structure FloerSlice.IsCarriedComplexOf (K : FloerSlice) {F : QuaternionBundle K.frame}
    {U : K.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : K.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : K.bundle.IsTurn F U b) (Q : SliceTerm F) (o : (K.datum.withBundle F Q).Signs)
    (V : Set ℍ[ℝ]) (G R : Gram) (A₀ : Form) (r : K.Space → ℍ[ℝ]) (f : Form → ℝ)
    (w : Fin 3 → ℍ[ℝ] → ℝ) (θ : Form) (cls : Form → K.Generator)
    (σ₀ : Border PairPath PairPath → ℤ) (σ : Form → Border PairPath PairPath → ℤ) : Prop extends
    K.IsCarriedFrom h Q o V G R A₀ r f where
  cls_eq : ∀ β ∈ criticalSet V G A₀ f, ∀ X : {B // Q.IsCritical B}, X.1 = toForm V R r F (β - A₀) →
    cls β = h.classes (N := K.datum.withBundle F Q) (P := K.datum.term) function_eq ⟦X⟧
  exists_isFramedBy : ∃ D : (K.datum.withBundle F Q).NormalSigns,
    D.Gives (fun s => K.degree (h.classes (N := K.datum.withBundle F Q) (P := K.datum.term)
      function_eq s)) o ∧ IsFramedBy (K.datum.withBundle F Q) V G R A₀ r f w D σ
  isOriented : IsOriented V G A₀ f w θ cls σ₀
    fun β b => (-lineSign) ^ (K.degree (cls β)).val * σ β b
  exists_isCountedBy : ∃ ε, IsCountedBy V G A₀ f w cls
    (fun β b => (-lineSign) ^ (K.degree (cls β)).val * σ β b) ε K.differential

section

variable {N : FloerSlice} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : N.Space → ℍ[ℝ]}
  {f : Form → ℝ} {w : Fin 3 → ℍ[ℝ] → ℝ} {θ : Form} {cls : Form → N.Generator}
  {σ₀ : Border PairPath PairPath → ℤ} {σ : Form → Border PairPath PairPath → ℤ}

/-- The complex of singular connections is carried along isomorphisms of bundles. -/
theorem FloerSlice.IsComplexOf.carry (H : N.IsComplexOf V G R A₀ r f w θ cls σ₀ σ)
    (hr : IsSphere V G A₀ R N.bundle r) (hf : IsTermOf V R r G A₀ f N.datum.term)
    {B : QuaternionBundle N.frame} {U : N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : N.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : B.IsTurn N.bundle U b) {P : SliceTerm B}
    (hPs : P.IsSmoothTerm)
    (hP : ∀ A, N.bundle.IsConnection A → P.function (h.carry A) = N.datum.term.function A) :
    (N.carry h hPs hP).IsCarriedComplexOf (F := N.bundle) h N.datum.term N.signs V G R A₀ r f w θ
      (h.classes (N := N.datum) hP ∘ cls) σ₀ σ where
  isSphere := hr
  isSmoothTerm := N.isSmoothTerm_term
  isTermOf := hf
  function_eq := hP
  carriesSigns := N.carriesSigns_carry h hPs hP
  cls_eq β hβ X hX := congrArg (h.classes (N := N.datum) hP) (H.cls_eq β hβ X hX)
  exists_isFramedBy := by
    obtain ⟨D, h1, h2⟩ := H.exists_isFramedBy
    refine ⟨D, ⟨fun B => ?_, h1.isNormal⟩, h2⟩
    exact (h1.degree_inl B).trans (congrArg N.degree (Equiv.symm_apply_apply _ _).symm)
  isOriented := by
    have h1 := H.isOriented.comp_equiv (h.classes (N := N.datum) hP)
    simpa only [FloerSlice.carry, Function.comp_apply, Equiv.symm_apply_apply] using h1
  exists_isCountedBy := by
    obtain ⟨ε, h1⟩ := H.exists_isCountedBy
    refine ⟨ε, ?_⟩
    simpa only [FloerSlice.carry, Function.comp_apply, Equiv.symm_apply_apply] using
      h1.comp_equiv (h.classes (N := N.datum) hP)

end

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form}
  {K : FloerSlice} {F : QuaternionBundle K.frame} {U : K.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : K.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {h : K.bundle.IsTurn F U b} {Q : SliceTerm F}
  {o : (K.datum.withBundle F Q).Signs} {a : AuxData Γ A₀} {R : Gram} {r : K.Space → ℍ[ℝ]}

/-- **The chain group of a link with an arc** is that of the slice: an oriented critical point is
its class with a sign. -/
theorem FloerSlice.IsCarriedFrom.exists_equiv [CompactSpace (Cover (𝓡 3) K.Space)]
    (H : K.IsCarriedFrom h Q o Γ.complement a.metric R A₀ r a.perturbation)
    (ha : IsTame Γ.complement a.metric A₀ a.perturbation) (J : TangentField Γ.link)
    (hc : (criticalSet Γ.complement a.metric A₀ a.perturbation).Nonempty → ∃ cls σ₀ σ,
      K.IsCarriedComplexOf h Q o Γ.complement a.metric R A₀ r a.perturbation
        (unitField a.metric J.toFun) a.basepoint cls σ₀ σ) :
    ∃ e : FloerChain a J ≃+ K.Chain, (∀ x, e (floerDifferential a J x) = K.boundary (e x)) ∧
      ((criticalSet Γ.complement a.metric A₀ a.perturbation).Nonempty → ∃ cls σ₀ σ,
        K.IsCarriedComplexOf h Q o Γ.complement a.metric R A₀ r a.perturbation
          (unitField a.metric J.toFun) a.basepoint cls σ₀ σ ∧
        ∀ p : SingularInstanton.Generator _ _ _ _ _ _,
          e (QuotientAddGroup.mk (Finsupp.single p 1)) = Finsupp.single (cls p.1.1)
            (p.sign σ₀ fun β b => (-lineSign) ^ (K.degree (cls β)).val * σ β b)) := by
  by_cases h1 : (criticalSet Γ.complement a.metric A₀ a.perturbation).Nonempty
  · obtain ⟨cls, σ₀, σ, h2⟩ := hc h1
    obtain ⟨ε, hε⟩ := h2.exists_isCountedBy
    obtain ⟨e, he, he'⟩ := K.exists_equiv_of_isCountedBy ha h2.isOriented hε
    exact ⟨e, he', fun _ => ⟨cls, σ₀, σ, h2, he⟩⟩
  · have h2 : IsEmpty K.Generator := ⟨fun s => h1 ⟨_,
      H.isSphere.add_ofForm_mem_criticalSet H.isTermOf ((h.classes (N := K.datum.withBundle F Q)
        (P := K.datum.term) H.function_eq).symm s).out.2⟩⟩
    have h3 : Subsingleton K.Chain := inferInstance
    have h4 : Subsingleton (FloerChain a J) := by
      rw [FloerChain, a.tame_eq ha]
      exact subsingleton_chain h1
    exact ⟨⟨⟨0, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _, fun h => (h1 h).elim⟩

private local instance (ζ : SimpleFunction) : MeasurableSpace (ConeSphere ζ) := borel _

private local instance (ζ : SimpleFunction) : BorelSpace (ConeSphere ζ) := ⟨rfl⟩

/-- **The complex of a link with an arc** over a slice with the same frames and an isomorphic
bundle: a copy of this slice has the complex. -/
theorem IsSphere.exists_isCarriedComplexOf (a : AuxData Γ A₀)
    (ha : IsTame Γ.complement a.metric A₀ a.perturbation) (J : TangentField Γ.link)
    {ζ : SimpleFunction} (hζ : IsDefiningFunction Γ ζ.toFun)
    {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T} {R : Gram}
    (h : IsSphere Γ.complement a.metric A₀ R F fun x : ConeSphere ζ => x.1)
    {S : FloerSlice} {q : ConeSphere ζ ≃ₜ S.Space}
    (hq : T.IsIdentification S.frame q.toOpenPartialHomeomorph) {g : ConeSphere ζ → ℍ[ℝ]}
    (hg : F.IsConjugation S.bundle q.toOpenPartialHomeomorph {x | x.1 ∈ Γ.complement} g) :
    ∃ (K : FloerSlice) (i : K.Space ≃ₜ S.Space),
      K.bundle.toMetricBundle.IsIdentification S.bundle.toMetricBundle i.toOpenPartialHomeomorph ∧
      CompactSpace (Cover (𝓡 3) K.Space) ∧
      (∀ y : Cover (𝓡 3) K.Space, (q.symm (i (proj y))).1 ∈ Γ.complement → y ∈ regular) ∧
      ∃ (F₀ : QuaternionBundle K.frame) (V : K.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
        (b : K.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (h : K.bundle.IsTurn F₀ V b) (Q : SliceTerm F₀)
        (o : (K.datum.withBundle F₀ Q).Signs),
        (∀ x, (q.symm (i x)).1 ∈ Γ.complement → ∀ p,
          V x p = (g (q.symm (i x)))⁻¹ * p * g (q.symm (i x))) ∧
        K.IsCarriedFrom h Q o Γ.complement a.metric R A₀ (fun x => (q.symm (i x)).1)
          a.perturbation ∧
        ((criticalSet Γ.complement a.metric A₀ a.perturbation).Nonempty → ∃ cls σ₀ σ,
          K.IsCarriedComplexOf h Q o Γ.complement a.metric R A₀ (fun x => (q.symm (i x)).1)
            a.perturbation (unitField a.metric J.toFun) a.basepoint cls σ₀ σ) := by
  obtain ⟨P, hP, hf⟩ := h.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ) ha
  obtain ⟨N, r, hN, h1⟩ := h.exists_isComplexOf a hζ hP (h.isTermOf hf) J
  have : CompactSpace (Cover (𝓡 3) (ConeSphere ζ)) :=
    inferInstanceAs (CompactSpace (Cover (𝓡 3) (sliceDatum P).Slice))
  obtain ⟨U, hU, hmul, hUg⟩ := hg.exists_isCovered
  obtain ⟨B, V, b, hB, hBS, hV⟩ := hq.exists_isTurn rfl rfl hmul hU
  have hg0 (x : ConeSphere ζ) : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.norm_eq_one x])
  replace hV (x : ConeSphere ζ) (hx : x.1 ∈ Γ.complement) (p : ℍ[ℝ]) :
      V x p = (g x)⁻¹ * p * g x := by
    rw [hV x (mem_regular_coneSphere hζ (by rwa [proj_lift]))]
    refine (LinearIsometryEquiv.symm_apply_eq _).2 ?_
    rw [hUg x ⟨trivial, hx⟩]
    simp [mul_assoc, hg0]
  have h2 : ∀ D : (Σ N : SliceDatum (𝓡 3), N.Slice → ℍ[ℝ]), D = ⟨sliceDatum P, fun x => x.1⟩ →
      ∃ (B : QuaternionBundle D.1.frame) (V : D.1.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
        (b : D.1.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (i : D.1.Slice ≃ₜ S.Space),
        B.IsTurn D.1.bundle V b ∧
        B.toMetricBundle.IsIdentification S.bundle.toMetricBundle i.toOpenPartialHomeomorph ∧
        (∀ x, (q.symm (i x)).1 ∈ Γ.complement → ∀ p,
          V x p = (g (q.symm (i x)))⁻¹ * p * g (q.symm (i x))) ∧
        (D.2 = fun x => (q.symm (i x)).1) ∧
        IsSphere Γ.complement a.metric A₀ R D.1.bundle D.2 ∧
        IsTermOf Γ.complement R D.2 a.metric A₀ a.perturbation D.1.term ∧
        CompactSpace (Cover (𝓡 3) D.1.Slice) ∧
        ∀ y : Cover (𝓡 3) D.1.Slice, (q.symm (i (proj y))).1 ∈ Γ.complement → y ∈ regular := by
    rintro _ rfl
    exact ⟨B, V, b, q, hB, hBS, fun x => by rw [q.symm_apply_apply]; exact hV x,
      funext fun x => by rw [q.symm_apply_apply], h, h.isTermOf hf, this,
      fun y => by rw [q.symm_apply_apply]; exact mem_regular_coneSphere hζ⟩
  obtain ⟨B, V, b, i, hB, hBS, hV, hi, hr, hf', hc, hreg⟩ := h2 _ hN
  replace hi : r = fun x => (q.symm (i x)).1 := hi
  obtain ⟨_, hK⟩ := hB.exists_sliceTerm
  obtain ⟨P', hPs, -, hP', -⟩ := hK N.datum.term
  refine ⟨N.carry hB (hPs N.isSmoothTerm_term) fun A _ => hP' A, i, hBS, hc, hreg, N.bundle, V, b,
    hB, N.datum.term, N.signs, hV, ⟨hi ▸ hr, N.isSmoothTerm_term, hi ▸ hf', fun A _ => hP' A,
      N.carriesSigns_carry hB _ _⟩, fun h3 => ?_⟩
  obtain ⟨cls, σ₀, σ, h4⟩ := h1 h3
  exact ⟨_, σ₀, σ, hi ▸ h4.carry hr hf' hB (hPs N.isSmoothTerm_term) fun A _ => hP' A⟩

end FurtherProofs.Orbifold
