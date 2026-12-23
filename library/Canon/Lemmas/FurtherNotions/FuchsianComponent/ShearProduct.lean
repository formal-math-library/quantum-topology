/-
The product of the shear-bend parameters on the component of a discrete homomorphism.
-/
import Canon.Lemmas.FareySet.Pleating.CuspVector
import Canon.Lemmas.Hyperbolic.FiniteOrder
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.FuchsianComponent
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.Stabilizer
import Canon.Lemmas.QuantumTeichmuller.Shadow.CuspMapParameters

/-!
# The product of the parameters determines the Fuchsian component

An injective homomorphism of the group of a punctured surface to `PSL(2, ℂ)` with parabolic values
at the cusps has exactly one equivariant map of the cusps to `ℂ ∪ {∞}`.  Along an ideal
triangulation the product of its shear-bend parameters is `1` or `-1`, as every edge has two ends.
The parameters are rational functions of the values of the homomorphism, so the sign is constant on
the components of the space of these homomorphisms, and it is `1` for a discrete one (Bonahon–Liu,
Lemma 39).  Hence the homomorphisms with product `1` are those in the component of a Fuchsian one.

## Main results

* `FurtherNotions.FuchsianComponent.exists_cuspMap`: the cusp map.
* `FurtherNotions.FuchsianComponent.prod_eq_one_of_mem_connectedComponentIn`: the product is `1`.
* `FurtherNotions.FuchsianComponent.exists_fuchsian_iff_prod_eq_one`: the Fuchsian component.
-/

open FareySet Hyperbolic Matrix
open FareySet.Developing (hdet)
open scoped MatrixGroups

namespace FurtherNotions.FuchsianComponent

/-! ### Parabolic elements and their fixed points -/

/-- Half the trace of a matrix times the matrix, minus one, depends on its class in `PSL(2, ℂ)`
only.  For a parabolic element it is the nilpotent part of the lift with trace `2`. -/
noncomputable def nilpotentPart : PSL(2, ℂ) → Matrix (Fin 2) (Fin 2) ℂ :=
  Quotient.lift (fun M : SL(2, ℂ) => (M.1.trace / 2) • M.1 - 1) fun M N h => by
    rcases (Pleated.coe_eq_coe_iff M N).1 (Quotient.sound h) with rfl | rfl
    · rfl
    · simp only [SpecialLinearGroup.coe_neg, Matrix.trace_neg, neg_div, neg_smul_neg]

/-- The nilpotent part is a continuous function. -/
theorem continuous_nilpotentPart : Continuous nilpotentPart := by
  refine Continuous.quotient_lift ?_ _
  have h : Continuous fun M : SL(2, ℂ) => M.1 := continuous_subtype_val
  exact ((h.matrix_trace.div_const 2).smul h).sub continuous_const

/-- The nilpotent part of the parabolic element of a vector. -/
theorem nilpotentPart_parabolicOf (W : ℂ × ℂ) :
    nilpotentPart (parabolicOf W : PSL(2, ℂ)) =
      !![-(W.1 * W.2), W.1 ^ 2; -W.2 ^ 2, W.1 * W.2] := by
  show ((parabolicOf W).1.trace / 2) • (parabolicOf W).1 - 1 = _
  rw [trace_fin_two, (parabolicOf_apply W).1, (parabolicOf_apply W).2.2.2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [parabolicOf]

/-- The trace of a product of two nilpotent parts. -/
theorem trace_nilpotentPart_mul (W W' : ℂ × ℂ) :
    (nilpotentPart (parabolicOf W : PSL(2, ℂ)) *
      nilpotentPart (parabolicOf W' : PSL(2, ℂ))).trace = -hdet W W' ^ 2 := by
  rw [nilpotentPart_parabolicOf, nilpotentPart_parabolicOf, trace_fin_two]
  simp [hdet]
  ring

/-- The trace of a product of four nilpotent parts. -/
theorem trace_nilpotentPart_mul_mul (W₁ W₂ W₃ W₄ : ℂ × ℂ) :
    (nilpotentPart (parabolicOf W₁ : PSL(2, ℂ)) * nilpotentPart (parabolicOf W₂ : PSL(2, ℂ)) *
      (nilpotentPart (parabolicOf W₃ : PSL(2, ℂ)) *
        nilpotentPart (parabolicOf W₄ : PSL(2, ℂ)))).trace =
      hdet W₁ W₂ * hdet W₂ W₃ * hdet W₃ W₄ * hdet W₄ W₁ := by
  simp only [nilpotentPart_parabolicOf]
  rw [trace_fin_two]
  simp [hdet]
  ring

/-- The fixed point of the parabolic element of a vector has the vector as coordinates. -/
theorem exists_parabolicFixedPoint_eq {W : ℂ × ℂ} (hW : W ≠ 0) :
    ∃ l : ℂ, l ≠ 0 ∧ homogeneousCoord (GeneralLinearGroup.parabolicFixedPoint
      (SpecialLinearGroup.toGL (parabolicOf W))) = l • W := by
  simp only [GeneralLinearGroup.parabolicFixedPoint, SpecialLinearGroup.coe_GL_coe_matrix,
    (parabolicOf_apply W).1, (parabolicOf_apply W).2.2.1, (parabolicOf_apply W).2.2.2]
  by_cases h : W.2 = 0
  · have h1 : W.1 ≠ 0 := fun h1 => hW (Prod.ext h1 h)
    refine ⟨W.1⁻¹, inv_ne_zero h1, ?_⟩
    simp [h, homogeneousCoord, Prod.ext_iff, h1]
  · refine ⟨W.2⁻¹, inv_ne_zero h, ?_⟩
    simp [h, homogeneousCoord, Prod.ext_iff]
    field_simp
    ring

/-- An element of `PSL(2, ℂ)` with parabolic lifts is that of a vector of coordinates of its only
fixed point. -/
theorem exists_vector {A : PSL(2, ℂ)} (hA : ∀ M : SL(2, ℂ), (M : PSL(2, ℂ)) = A →
      (SpecialLinearGroup.toGL M).IsParabolic) :
    ∃ (W : ℂ × ℂ) (ζ : OnePoint ℂ), (parabolicOf W : PSL(2, ℂ)) = A ∧
      (∃ l : ℂ, l ≠ 0 ∧ homogeneousCoord ζ = l • W) ∧ ∀ ξ, pslBoundary A ξ = ξ ↔ ξ = ζ := by
  obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective A
  obtain ⟨W, hW, hWM⟩ := exists_parabolicOf (hA M hM)
  refine ⟨W, _, hWM.trans hM, exists_parabolicFixedPoint_eq hW, fun ξ => ?_⟩
  rw [← hM, ← hWM]
  exact (hA _ (hWM.trans hM)).smul_eq_self_iff

/-- The cross-ratio of the fixed points of four parabolic elements. -/
noncomputable def fixedRatio (A : Fin 4 → PSL(2, ℂ)) : ℂ :=
  -(nilpotentPart (A 0) * nilpotentPart (A 1) *
      (nilpotentPart (A 2) * nilpotentPart (A 3))).trace /
    ((nilpotentPart (A 0) * nilpotentPart (A 1)).trace *
      (nilpotentPart (A 2) * nilpotentPart (A 3)).trace)

/-- The shear-bend parameter of four points from parabolic elements that fix them. -/
theorem shearBendRatio_eq_fixedRatio {A : Fin 4 → PSL(2, ℂ)} {z : Fin 4 → OnePoint ℂ}
    (h : ∀ i, ∃ W : ℂ × ℂ, (parabolicOf W : PSL(2, ℂ)) = A i ∧
      ∃ l : ℂ, l ≠ 0 ∧ homogeneousCoord (z i) = l • W) (h01 : z 0 ≠ z 1) (h23 : z 2 ≠ z 3) :
    shearBendRatio (z 1) (z 3) (z 0) (z 2) = fixedRatio A ∧
      (nilpotentPart (A 0) * nilpotentPart (A 1)).trace *
        (nilpotentPart (A 2) * nilpotentPart (A 3)).trace ≠ 0 := by
  choose W hW l hl hz using h
  have hbr (i j : Fin 4) : idealBracket (z i) (z j) = l i * l j * hdet (W i) (W j) := by
    simp only [idealBracket, hz, hdet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hne {i j : Fin 4} (h : z i ≠ z j) : hdet (W i) (W j) ≠ 0 := fun e =>
    h (idealBracket_eq_zero_iff.1 (by rw [hbr, e, mul_zero]))
  have hs (i j : Fin 4) : hdet (W i) (W j) = -hdet (W j) (W i) := by
    simp only [hdet]
    ring
  have h1 := hne h01
  have h2 := hne h23
  rw [shearBendRatio, fixedRatio]
  simp only [← hW, trace_nilpotentPart_mul, trace_nilpotentPart_mul_mul, hbr]
  refine ⟨?_, by simp [h1, h2]⟩
  rw [hs 1 2, hs 3 0]
  have := hl 0
  have := hl 1
  have := hl 2
  have := hl 3
  field_simp

/-! ### The cusp map -/

section CuspMap

variable {G : Type*} [Group G] (C : Type*) [MulAction G C]

/-- The homomorphism sends the elements that fix a cusp, other than `1`, to parabolic ones. -/
abbrev HasParabolicCusps (s : G →* PSL(2, ℂ)) : Prop :=
  ∀ (c : C) (g : G), g • c = c → g ≠ 1 → ∀ M : SL(2, ℂ), (M : PSL(2, ℂ)) = s g →
    (SpecialLinearGroup.toGL M).IsParabolic

variable {C} {s : G →* PSL(2, ℂ)}

/-- The squared trace is `4` at the elements that fix a cusp. -/
theorem HasParabolicCusps.sq_eq_four (hpar : HasParabolicCusps C s) (c : C) (g : G)
    (hg : g • c = c) (A : SL(2, ℂ)) (hA : QuotientGroup.mk A = s g) :
    (A 0 0 + A 1 1) ^ 2 = 4 := by
  rcases eq_or_ne g 1 with rfl | hg1
  · rw [map_one, ← QuotientGroup.mk_one] at hA
    rcases (Pleated.coe_eq_coe_iff _ _).1 hA.symm with rfl | rfl <;> norm_num
  · have h1 : A.1.discr = 0 := (hpar c g hg hg1 A hA).2
    rw [Matrix.discr_fin_two, A.2, Matrix.trace_fin_two] at h1
    linear_combination h1

/-- **The cusp map of an injective homomorphism with parabolic cusps.** -/
theorem exists_cuspMap (hs : Function.Injective s) (hpar : HasParabolicCusps C s)
    (hone : ∀ (g : G) (c c' : C), c ≠ c' → g • c = c → g • c' = c' → g = 1)
    (hcusp : ∀ c : C, ∃ g : G, MulAction.stabilizer G c = Subgroup.zpowers g ∧ g ≠ 1) :
    ∃ z : C → OnePoint ℂ, Function.Injective z ∧ (∀ g c, z (g • c) = pslBoundary (s g) (z c)) ∧
      (∀ (c : C) (g : G), g • c = c → g ≠ 1 → ∃ W : ℂ × ℂ, (parabolicOf W : PSL(2, ℂ)) = s g ∧
        ∃ l : ℂ, l ≠ 0 ∧ homogeneousCoord (z c) = l • W) ∧
      ∀ z' : C → OnePoint ℂ, (∀ g c, z' (g • c) = pslBoundary (s g) (z' c)) → z' = z := by
  choose γ hγ hγ1 using hcusp
  have hγc (c : C) : γ c • c = c :=
    MulAction.mem_stabilizer_iff.1 (hγ c ▸ Subgroup.mem_zpowers (γ c))
  choose W z hWγ hzW hfix using fun c => exists_vector (hpar c (γ c) (hγc c) (hγ1 c))
  have key (c : C) (g : G) (hg : g • c = c) (hg1 : g ≠ 1) :
      (∀ ξ, pslBoundary (s g) ξ = ξ ↔ ξ = z c) ∧ ∃ W : ℂ × ℂ, (parabolicOf W : PSL(2, ℂ)) = s g ∧
        ∃ l : ℂ, l ≠ 0 ∧ homogeneousCoord (z c) = l • W := by
    obtain ⟨W', ζ', hWg, hζ, hfix'⟩ := exists_vector (hpar c g hg hg1)
    obtain ⟨n, rfl⟩ : g ∈ Subgroup.zpowers (γ c) := hγ c ▸ hg
    have h : pslBoundary (s (γ c ^ n)) (z c) = z c := by
      rw [map_zpow, map_zpow]
      exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self ((hfix c _).2 rfl) n
    rw [hfix'] at h
    rw [h]
    exact ⟨hfix', W', hWg, hζ⟩
  refine ⟨z, fun c c' h => ?_, fun g c => ?_, fun c g hg hg1 => (key c g hg hg1).2,
    fun z' hz' => funext fun c => (hfix c _).1 (by rw [← hz', hγc])⟩
  · by_contra hne
    obtain ⟨l, hl, e⟩ := hzW c
    obtain ⟨l', hl', e'⟩ := hzW c'
    have ht : W c' = (l'⁻¹ * l) • W c := by
      rw [mul_smul, ← e, h, e', inv_smul_smul₀ hl']
    have hcomm : s (γ c * γ c') = s (γ c' * γ c) := by
      rw [map_mul, map_mul, ← hWγ, ← hWγ, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ht,
        parabolicOf_comm]
    have e := hs hcomm
    have hfix : γ c' • γ c • c' = γ c • c' := by rw [← mul_smul, ← e, mul_smul, hγc]
    have hfix' : γ c • c' = c' := by
      by_contra hne'
      exact hγ1 c' (hone _ _ _ (Ne.symm hne') (hγc c') hfix)
    exact hγ1 c (hone _ _ _ hne (hγc c) hfix')
  · refine (((key (g • c) (g * γ c * g⁻¹) (by simp [mul_smul, hγc])
      (by simpa using hγ1 c)).1 _).1 ?_).symm
    simp [(hfix c _).2 rfl]

end CuspMap

/-! ### Discrete groups -/

/-- The preimage in `SL(2, ℂ)` of a discrete subgroup of `PSL(2, ℂ)` is discrete. -/
theorem discreteTopology_comap_mk (H : Subgroup PSL(2, ℂ)) [DiscreteTopology H] :
    DiscreteTopology (H.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)))) := by
  refine discreteTopology_of_isOpen_singleton_one ?_
  obtain ⟨U, hU, hU1⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set H))
  refine isOpen_induced_iff.2 ⟨QuotientGroup.mk ⁻¹' U ∩ {-1}ᶜ,
    (hU.preimage continuous_quot_mk).inter isClosed_singleton.isOpen_compl, Set.ext fun γ => ?_⟩
  constructor
  · rintro ⟨hγU, hγ⟩
    have h1 : (⟨QuotientGroup.mk γ.1, γ.2⟩ : H) ∈ ({1} : Set H) := hU1 ▸ hγU
    have h2 : ((1 : SL(2, ℂ)) : PSL(2, ℂ)) = γ.1 := (congrArg Subtype.val h1).symm
    exact Subtype.ext (((Pleated.coe_eq_coe_iff _ _).1 h2).resolve_right hγ)
  · rintro rfl
    have h1 : (1 : H) ∈ (Subtype.val ⁻¹' U : Set H) := hU1.symm ▸ Set.mem_singleton (1 : H)
    refine ⟨h1, fun h => ?_⟩
    have h2 := congrArg (fun M : SL(2, ℂ) => M 0 0) h
    norm_num at h2

/-- A discrete subgroup of `PSL(2, ℂ)` acts properly discontinuously on hyperbolic space. -/
theorem finite_closedBall_of_discrete {H : Subgroup PSL(2, ℂ)} (hd : DiscreteTopology H)
    (c : UpperHalfSpace) (s : ℝ) :
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace | g ∈ H.map pslIsometry ∧
      (g '' Metric.closedBall c s ∩ Metric.closedBall c s).Nonempty}.Finite := by
  have hle : H.map pslIsometry ≤ orientationPreserving := by
    rintro _ ⟨A, -, rfl⟩
    obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective A
    exact ⟨M, rfl⟩
  have he : (H.map pslIsometry).comap moebius =
      H.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℂ))) :=
    Subgroup.ext fun M => Subgroup.mem_map_iff_mem (x := (M : PSL(2, ℂ)))
      pslIsometry_injective_of_moebius
  exact (discreteTopology_comap_moebius_iff hle).1 (he ▸ discreteTopology_comap_mk H) c s

/-! ### The product of the parameters -/

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {g₀ p₀ : ℕ}

/-- On a punctured surface the stabiliser of a cusp is cyclic and not trivial. -/
theorem exists_generator (T : IdealTriangulation G p cusp ι) (hS : Surface.IsOfType S g₀ 0 p₀)
    (c : C) : ∃ g : G, MulAction.stabilizer G c = Subgroup.zpowers g ∧ g ≠ 1 := by
  obtain ⟨n, T₀, π, h⟩ := T.exists_isPatternUnder hS
  obtain ⟨g, hg, hg'⟩ := h.exists_stabilizer_eq_zpowers c
  exact ⟨g, hg, fun h1 => one_ne_zero (hg' 1 (by rw [zpow_one, h1]))⟩

variable [Fintype ι] {r : G →* PSL(2, ℂ)} {z : C → OnePoint ℂ} {x : ι → ℂ}

/-- On a punctured surface the square of the product of the parameters is `1`, as every edge has two
ends. -/
theorem prod_sq_eq_one (T : IdealTriangulation G p cusp ι) (hS : Surface.IsOfType S g₀ 0 p₀)
    (hpar : HasParabolicCusps C r) (hz : ∀ g c, z (g • c) = pslBoundary (r g) (z c))
    (hinj : Function.Injective z) (hx0 : ∀ e, x e ≠ 0)
    (hx : ∀ (e : ι) (v₁ v₂ v₃ v₄ : C), T.IsLiftedSquare v₁ v₂ v₃ v₄ →
      T.label s(v₂, v₄) = some e → x e = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃)) :
    (∏ e, x e) ^ 2 = 1 := by
  classical
  obtain ⟨n, T₀, π, h⟩ := T.exists_isPatternUnder hS
  obtain ⟨vtx, hvtx, -, hiff⟩ := h.exists_vertexMap
  have : Finite (Quot (Surface.CornerGlued T₀.side)) :=
    Finite.of_surjective (Quot.mk _) Quot.exists_rep
  have := Fintype.ofFinite (Quot (Surface.CornerGlued T₀.side))
  have hab (e : ι) : ∃ a b, T.label s(a, b) = some e := by
    obtain ⟨s, hs⟩ := T.exists_label_eq e
    induction s using Sym2.ind with
    | _ a b => exact ⟨a, b, hs⟩
  choose α β hαβ using hab
  have hinv (g : G) (c : C) : vtx (g • c) = vtx c := ((hiff c (g • c)).2 ⟨g, rfl⟩).symm
  have hK (w : Quot (Surface.CornerGlued T₀.side)) := h.prod_squareRatio_zpow_eq_one hvtx hz hinj
    hpar.sq_eq_four hx hx0 w
    (K := fun e => (if vtx (α e) = w then 1 else 0) + (if vtx (β e) = w then 1 else 0))
    fun a b e he => by
      obtain ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := T.exists_smul_eq_mk (hαβ e) he
      · simp only [hinv]
      · simp only [hinv]
        exact add_comm _ _
  have h1 := Finset.prod_congr rfl fun w (_ : w ∈ Finset.univ) => hK w
  rw [Finset.prod_comm, Finset.prod_const_one] at h1
  rw [← Finset.prod_pow, ← h1]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Finset.prod_congr rfl fun w _ => zpow_add₀ (hx0 e) _ _, Finset.prod_mul_distrib]
  simp [sq]

/-- The product of the parameters of a discrete homomorphism is `1`. -/
theorem prod_eq_one_of_discrete (T : IdealTriangulation G p cusp ι)
    (hS : Surface.IsOfType S g₀ 0 p₀) (hr : Function.Injective r) (hpar : HasParabolicCusps C r)
    (hd : DiscreteTopology r.range) (hz : ∀ g c, z (g • c) = pslBoundary (r g) (z c))
    (hx : ∀ (e : ι) (v₁ v₂ v₃ v₄ : C), T.IsLiftedSquare v₁ v₂ v₃ v₄ →
      T.label s(v₂, v₄) = some e → x e = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃)) :
    ∏ e, x e = 1 := by
  obtain ⟨n, T₀, π, h⟩ := T.exists_isPatternUnder hS
  obtain ⟨W, z', -, hWr, hsep, hfin, hpt, -, -, huniq⟩ := exists_cuspVector
    (finite_closedBall_of_discrete hd) (fun g => ⟨r g, ⟨g, rfl⟩, rfl⟩) hr T.eq_one_of_smul_eq
    fun c => by
      obtain ⟨g, hg, hg1⟩ := exists_generator T hS c
      exact ⟨g, hg, hpar c g (MulAction.mem_stabilizer_iff.1 (hg ▸ Subgroup.mem_zpowers g)) hg1⟩
  obtain rfl := huniq z hz
  exact IdealTriangulation.prod_eq_one_of_cuspVector h.isInnerEdge
    (fun g => (hWr g).imp fun A hA => hA.2) hsep hfin hpt hx

/-- The product of the parameters is a continuous function of the homomorphism. -/
theorem exists_continuousOn_prod (T : IdealTriangulation G p cusp ι)
    (hS : Surface.IsOfType S g₀ 0 p₀) : ∃ H : (G → PSL(2, ℂ)) → ℂ,
      ContinuousOn H {f | ∃ s : G →* PSL(2, ℂ), Function.Injective s ∧ HasParabolicCusps C s ∧
        ⇑s = f} ∧
      ∀ s : G →* PSL(2, ℂ), Function.Injective s → HasParabolicCusps C s →
        ∀ (z : C → OnePoint ℂ) (x : ι → ℂ), (∀ g c, z (g • c) = pslBoundary (s g) (z c)) →
          (∀ (e : ι) (v₁ v₂ v₃ v₄ : C), T.IsLiftedSquare v₁ v₂ v₃ v₄ →
            T.label s(v₂, v₄) = some e → x e = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃)) →
          H s = ∏ e, x e := by
  obtain ⟨n, T₀, π, h⟩ := T.exists_isPatternUnder hS
  choose γ hγ hγ1 using exists_generator T hS
  have hsq (e : ι) : ∃ v : Fin 4 → C, T.IsLiftedSquare (v 0) (v 1) (v 2) (v 3) ∧
      T.label s(v 1, v 3) = some e := by
    obtain ⟨s, hs⟩ := T.exists_label_eq e
    induction s using Sym2.ind with
    | _ v₂ v₄ =>
      obtain ⟨v₁, v₃, hq⟩ := (h.isInnerEdge e).exists_isLiftedSquare hs
      exact ⟨![v₁, v₂, v₃, v₄], hq, hs⟩
  choose v hv hve using hsq
  have key (s : G →* PSL(2, ℂ)) (hs : Function.Injective s) (hpar : HasParabolicCusps C s) :
      ∃ z : C → OnePoint ℂ,
        (∀ z' : C → OnePoint ℂ, (∀ g c, z' (g • c) = pslBoundary (s g) (z' c)) → z' = z) ∧
        ∀ e, shearBendRatio (z (v e 1)) (z (v e 3)) (z (v e 0)) (z (v e 2)) =
          fixedRatio (fun i => s (γ (v e i))) ∧
            (nilpotentPart (s (γ (v e 0))) * nilpotentPart (s (γ (v e 1)))).trace *
              (nilpotentPart (s (γ (v e 2))) * nilpotentPart (s (γ (v e 3)))).trace ≠ 0 := by
    obtain ⟨z, hinj, -, hfix, huniq⟩ := exists_cuspMap hs hpar T.eq_one_of_smul_eq
      (exists_generator T hS)
    refine ⟨z, huniq, fun e => shearBendRatio_eq_fixedRatio (z := fun i => z (v e i))
      (fun i => hfix _ _ (MulAction.mem_stabilizer_iff.1 (hγ _ ▸ Subgroup.mem_zpowers _)) (hγ1 _))
      (fun h => (hv e).2.2.1.ne (hinj h)) fun h => (hv e).2.2.2.2.1.ne (hinj h)⟩
  refine ⟨fun f => ∏ e, fixedRatio fun i => f (γ (v e i)), ?_, fun s hs hpar z x hz hx => ?_⟩
  · refine continuousOn_finsetProd _ fun e _ => ?_
    have hc (i : Fin 4) : Continuous fun f : G → PSL(2, ℂ) => nilpotentPart (f (γ (v e i))) :=
      continuous_nilpotentPart.comp (continuous_apply _)
    refine (((hc 0).mul (hc 1)).mul ((hc 2).mul (hc 3))).matrix_trace.neg.continuousOn.div
      (((hc 0).mul (hc 1)).matrix_trace.mul ((hc 2).mul (hc 3)).matrix_trace).continuousOn ?_
    rintro _ ⟨s, hs, hpar, rfl⟩
    obtain ⟨z, -, hz⟩ := key s hs hpar
    exact (hz e).2
  · obtain ⟨z', huniq, hz'⟩ := key s hs hpar
    obtain rfl := huniq z hz
    exact Finset.prod_congr rfl fun e _ => by rw [hx e _ _ _ _ (hv e) (hve e), (hz' e).1]

/-- **The component of a discrete homomorphism.**  On a punctured surface let `r` be in the
component of a discrete homomorphism, among the injective homomorphisms with parabolic values at
the cusps.  Then the product of the shear-bend parameters of its cusp map is `1`. -/
theorem prod_eq_one_of_mem_connectedComponentIn (T : IdealTriangulation G p cusp ι)
    (hS : Surface.IsOfType S g₀ 0 p₀) {r₁ : G →* PSL(2, ℂ)} (hd : DiscreteTopology r₁.range)
    (hr : (⇑r : G → PSL(2, ℂ)) ∈ connectedComponentIn {f | ∃ s : G →* PSL(2, ℂ),
      Function.Injective s ∧ HasParabolicCusps C s ∧ ⇑s = f} ⇑r₁)
    (hz : ∀ g c, z (g • c) = pslBoundary (r g) (z c))
    (hx : ∀ (e : ι) (v₁ v₂ v₃ v₄ : C), T.IsLiftedSquare v₁ v₂ v₃ v₄ →
      T.label s(v₂, v₄) = some e → x e = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃)) :
    ∏ e, x e = 1 := by
  obtain ⟨H, hcont, hH⟩ := exists_continuousOn_prod T hS
  have hr₁ := connectedComponentIn_nonempty_iff.1 ⟨_, hr⟩
  have hmem := mem_connectedComponentIn hr₁
  have hsub := connectedComponentIn_subset {f | ∃ s : G →* PSL(2, ℂ), Function.Injective s ∧
    HasParabolicCusps C s ∧ ⇑s = f} ⇑r₁
  -- the parameters of the homomorphisms in the component
  have hpar (s : G →* PSL(2, ℂ)) (hs : Function.Injective s) (hpar : HasParabolicCusps C s) :
      H s ^ 2 = 1 ∧ (DiscreteTopology s.range → H s = 1) := by
    obtain ⟨n, T₀, π, h⟩ := T.exists_isPatternUnder hS
    obtain ⟨z, hinj, hz, -⟩ := exists_cuspMap hs hpar T.eq_one_of_smul_eq (exists_generator T hS)
    obtain ⟨Y, hY, hY0, -⟩ := IdealTriangulation.exists_squareRatio_family (p := p) (cusp := cusp)
      (ι := ι) (shearBendRatio_smul_of_equivariant hz) hinj
    rw [hH s hs hpar z (Y T) hz (hY T)]
    exact ⟨prod_sq_eq_one T hS hpar hz hinj (fun e => hY0 T e (h.isInnerEdge e)) (hY T),
      fun hd => prod_eq_one_of_discrete T hS hs hpar hd hz (hY T)⟩
  have hsq : Set.EqOn (H ^ 2) 1 (connectedComponentIn {f | ∃ s : G →* PSL(2, ℂ),
      Function.Injective s ∧ HasParabolicCusps C s ∧ ⇑s = f} ⇑r₁) := fun f hf => by
    obtain ⟨s, hs, hs', rfl⟩ := hsub hf
    exact (hpar s hs hs').1
  have hone : H r₁ = 1 := by
    obtain ⟨s, hs, hs', he⟩ := hr₁
    obtain rfl : s = r₁ := DFunLike.coe_injective he
    exact (hpar s hs hs').2 hd
  obtain ⟨s, hs, hs', he⟩ := hsub hr
  obtain rfl : s = r := DFunLike.coe_injective he
  rw [← hH s hs hs' z x hz hx]
  rcases isPreconnected_connectedComponentIn.eq_one_or_eq_neg_one_of_sq_eq (hcont.mono hsub) hsq
    with h1 | h1
  · exact h1 hr
  · have h2 := (h1 hmem).symm.trans hone
    norm_num at h2

/-- **The Fuchsian component of a punctured surface.**  An injective homomorphism with parabolic
values at the cusps is in the component of a discrete real one if and only if the product of the
shear-bend parameters of its cusp map is `1`. -/
theorem exists_fuchsian_iff_prod_eq_one [Countable G] (T : IdealTriangulation G p cusp ι)
    (hS : Surface.IsOfType S g₀ 0 p₀) (hr : Function.Injective r) (hpar : HasParabolicCusps C r)
    (hz : ∀ g c, z (g • c) = pslBoundary (r g) (z c))
    (hx : ∀ (e : ι) (v₁ v₂ v₃ v₄ : C), T.IsLiftedSquare v₁ v₂ v₃ v₄ →
      T.label s(v₂, v₄) = some e → x e = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃)) :
    (∃ r₁ : G →* PSL(2, ℂ), Function.Injective r₁ ∧ DiscreteTopology r₁.range ∧
      (∀ g : G, ∃ M : SL(2, ℝ),
        (SpecialLinearGroup.map (algebraMap ℝ ℂ) M : PSL(2, ℂ)) = r₁ g) ∧
      (⇑r : G → PSL(2, ℂ)) ∈ connectedComponentIn {f | ∃ s : G →* PSL(2, ℂ),
        Function.Injective s ∧ HasParabolicCusps C s ∧ ⇑s = f} ⇑r₁) ↔ ∏ e, x e = 1 := by
  constructor
  · rintro ⟨r₁, -, hd, -, hmem⟩
    exact prod_eq_one_of_mem_connectedComponentIn T hS hd hmem hz hx
  · intro h
    obtain ⟨z', hinj, -, -, huniq⟩ := exists_cuspMap hr hpar T.eq_one_of_smul_eq
      (exists_generator T hS)
    obtain rfl := huniq z hz
    obtain ⟨r₁, h1, -, h2, h3, h4⟩ := T.exists_typePreserving_fuchsian hS hr hpar.sq_eq_four hz
      hinj hx h
    exact ⟨r₁, h1, h2, h3, h4⟩

end FurtherNotions.FuchsianComponent
