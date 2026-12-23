/-
The bundle of the obstructions of the fixed maps with one graph.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.ConstantRepresentation
import Canon.Lemmas.GromovWitten.FixedMaps.ObstructionLimit
import Canon.Lemmas.GromovWitten.ToricMaps.Bundles
import Canon.Lemmas.GromovWitten.ToricMaps.FormAction
import Canon.Lemmas.GromovWitten.ToricMaps.FormLimit
import Canon.Lemmas.GromovWitten.ToricMaps.FormWeights

/-!
# The bundle of the obstructions

The graph of a fixed map to a toric threefold `X` gives a map `f` on every curve `C` that is put
together along the graph.  The spaces `H¹(C, f^*TX)` are the fibres of a torus bundle over the
product of the moduli spaces of the curves at the vertices.  It is the sum of the dual Hodge bundles
of these curves, with the weights of the torus at the fixed points, and of a constant bundle for the
spheres.

## Main definitions

* `GromovWitten.CurveObjects.Representation.single`: the fibres of one curve bundle.
* `GromovWitten.ToricTriangulation.MapGraph.obstructionParts`: the parts of an obstruction.

## Main result

* `GromovWitten.ToricTriangulation.MapGraph.hasBundle_obstructions`: the bundle.
-/

open Filter Set Topology RiemannSurface StableMappingClass.Moduli

noncomputable section

section

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- The values of converging linear forms at converging vectors converge. -/
theorem tendsto_dual_apply {α : Type*} {l : Filter α} {μ : α → Module.Dual ℂ W}
    {μ₀ : Module.Dual ℂ W} {x : α → W} {x₀ : W}
    (hμ : ∀ y, Tendsto (fun a => μ a y) l (𝓝 (μ₀ y)))
    (hx : ∀ φ : Module.Dual ℂ W, Tendsto (fun a => φ (x a)) l (𝓝 (φ x₀))) :
    Tendsto (fun a => μ a (x a)) l (𝓝 (μ₀ x₀)) := by
  let b := Module.finBasis ℂ W
  have h (μ : Module.Dual ℂ W) (y : W) : μ y = ∑ i, b.coord i y * μ (b i) := by
    conv_lhs => rw [← b.sum_repr y, map_sum]
    simp
  rw [h μ₀]
  exact (tendsto_finsetSum _ fun i _ => (hx (b.coord i)).mul (hμ (b i))).congr fun a => (h _ _).symm

/-- Linear forms converge when their values do so. -/
theorem tendsto_dual_dual {α : Type*} {l : Filter α} {μ : α → Module.Dual ℂ W}
    {μ₀ : Module.Dual ℂ W} (hμ : ∀ y, Tendsto (fun a => μ a y) l (𝓝 (μ₀ y)))
    (φ : Module.Dual ℂ (Module.Dual ℂ W)) : Tendsto (fun a => φ (μ a)) l (𝓝 (φ μ₀)) := by
  obtain ⟨y, rfl⟩ := (Module.evalEquiv ℂ W).surjective φ
  exact hμ y

end

namespace GromovWitten

namespace CurveObjects.Representation

variable {V : Type} {g n : V → ℕ} (𝒜 : CurveObjects g n) (v : V) {ι : Type} [Fintype ι]
  (B : CurveBundle (g v) (n v) fun _ : ι => 1) (w : ℂ)

/-- The **fibres of a curve bundle** at the curves of the vertex `v`, on which the torus acts with
the weight `w`. -/
def single : 𝒜.Representation where
  space A := B.fibre (𝒜.part A v)
  action _ := w • LinearMap.id
  map I := (B.map (𝒜.isoPart I v) (𝒜.isNodalIso I v)).toLinearMap
  map_action _ := map_smul _ w
  TendsTo h x x₀ := B.TendsToVector (h v) x x₀

theorem hasBundle_single : (single 𝒜 v B w).HasBundle (.single v B w) :=
  .single (fun _ => .refl ℂ _) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ _ => Iff.rfl

end CurveObjects.Representation

namespace ToricTriangulation.MapGraph

open CurveGraph (JoinedCurve)
open CurveObjects.Representation (HasBundle single hasBundle_single)

variable {X : ToricTriangulation} {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] {n : ℕ}
  (L : X.MapGraph V E n) (hL : L.IsConnected) (u : Fin 3 → ℂ) (A : JoinedCurve L.toCurveGraph)

/-! ### Differentials on one part -/

/-- A regular differential on the curve of a vertex, as a **differential on the whole curve**. -/
def ofVertex (v : {v // ¬ L.IsPoint v}) (l : Fin 3) :
    regularOneForms (A.part v).node →ₗ[ℂ] tangentForms A.domain.node (L.toMap A) :=
  (L.formParts A).symm.toLinearMap ∘ₗ .inl ℂ _ _ ∘ₗ .single ℂ _ v ∘ₗ
    .single ℂ (fun _ : Fin 3 => regularOneForms (A.part v).node) l

/-- Differentials on the spheres, as a **differential on the whole curve**. -/
def ofCover : L.coverForms →ₗ[ℂ] tangentForms A.domain.node (L.toMap A) :=
  (L.formParts A).symm.toLinearMap ∘ₗ .inr ℂ _ _

variable {A} in
/-- A differential is determined by its parts. -/
theorem ext_parts {θ θ' : tangentForms A.domain.node (L.toMap A)}
    (h : ∀ v l, L.vertexPart A θ v l = L.vertexPart A θ' v l)
    (h' : L.coverPart A θ = L.coverPart A θ') : θ = θ' :=
  (L.formParts A).injective (Prod.ext (funext₂ h) h')

section

variable (v : {v // ¬ L.IsPoint v}) (l : Fin 3) (ω : regularOneForms (A.part v).node)
  (η : L.coverForms)

theorem vertexPart_ofVertex : L.vertexPart A (L.ofVertex A v l ω) = Pi.single v (Pi.single l ω) :=
  congrArg Prod.fst ((L.formParts A).apply_symm_apply _)

theorem coverPart_ofVertex : L.coverPart A (L.ofVertex A v l ω) = 0 :=
  congrArg Prod.snd ((L.formParts A).apply_symm_apply _)

theorem vertexPart_ofCover : L.vertexPart A (L.ofCover A η) = 0 :=
  congrArg Prod.fst ((L.formParts A).apply_symm_apply _)

theorem coverPart_ofCover : L.coverPart A (L.ofCover A η) = η :=
  congrArg Prod.snd ((L.formParts A).apply_symm_apply _)

/-- **The torus** on a differential at a vertex. -/
theorem formAction_ofVertex : L.formAction hL u A (L.ofVertex A v l ω) =
    L.ofVertex A v l (-X.torusWeight u (L.place v) (l + 1) • ω) := by
  refine L.ext_parts (fun v' l' => ?_) ?_
  · rw [vertexPart_formAction, vertexPart_ofVertex, vertexPart_ofVertex]
    obtain rfl | hv := eq_or_ne v' v
    · obtain rfl | hl := eq_or_ne l' l <;> simp [*]
    · simp [hv]
  · rw [coverPart_formAction, coverPart_ofVertex, coverPart_ofVertex, map_zero]

/-- **The torus** on differentials on the spheres. -/
theorem formAction_ofCover :
    L.formAction hL u A (L.ofCover A η) = L.ofCover A (L.coverFormAction u η) := by
  refine L.ext_parts (fun v l => ?_) ?_
  · rw [vertexPart_formAction, vertexPart_ofCover, vertexPart_ofCover]
    exact smul_zero _
  · rw [coverPart_formAction, coverPart_ofCover, coverPart_ofCover]

end

/-- A differential is the sum of its parts. -/
theorem sum_ofVertex (θ : tangentForms A.domain.node (L.toMap A)) :
    ∑ v, ∑ l, L.ofVertex A v l (L.vertexPart A θ v l) + L.ofCover A (L.coverPart A θ) = θ := by
  let f : (∀ v : {v // ¬ L.IsPoint v}, Fin 3 → regularOneForms (A.part v).node) →ₗ[ℂ]
      tangentForms A.domain.node (L.toMap A) := (L.formParts A).symm.toLinearMap ∘ₗ .inl ℂ _ _
  have h (v) : ∑ l, L.ofVertex A v l (L.vertexPart A θ v l) =
      f (Pi.single v (L.vertexPart A θ v)) := by
    refine (map_sum (f ∘ₗ .single ℂ _ v) (fun l => Pi.single l (L.vertexPart A θ v l)) _).symm.trans
      ?_
    rw [Finset.univ_sum_single]
    rfl
  rw [Finset.sum_congr rfl fun v _ => h v, ← map_sum, Finset.univ_sum_single]
  refine (map_add (L.formParts A).symm _ _).symm.trans ((LinearEquiv.symm_apply_eq _).2 ?_)
  exact Prod.ext (add_zero _) (zero_add _)

section

variable {A} {A' : JoinedCurve L.toCurveGraph} (I : A.Iso A')

/-- **Isomorphisms** on a differential at a vertex. -/
theorem pullForms_ofVertex (v : {v // ¬ L.IsPoint v}) (l : Fin 3)
    (ω : regularOneForms (A'.part v).node) : L.pullForms I (L.ofVertex A' v l ω) =
      L.ofVertex A v l ((regularMap (I.part v) (I.isNodalIso v)).symm ω) := by
  refine L.ext_parts (fun v' l' => (regularMap (I.part v') (I.isNodalIso v')).injective ?_) ?_
  · rw [vertexPart_pullForms, vertexPart_ofVertex, vertexPart_ofVertex]
    obtain rfl | hv := eq_or_ne v' v
    · obtain rfl | hl := eq_or_ne l' l <;> simp [*]
    · simp [hv]
  · rw [coverPart_pullForms, coverPart_ofVertex, coverPart_ofVertex]

/-- **Isomorphisms** on differentials on the spheres. -/
theorem pullForms_ofCover (η : L.coverForms) :
    L.pullForms I (L.ofCover A' η) = L.ofCover A η := by
  refine L.ext_parts (fun v l => (regularMap (I.part v) (I.isNodalIso v)).injective ?_) ?_
  · rw [vertexPart_pullForms, vertexPart_ofCover, vertexPart_ofCover]
    exact (map_zero _).symm
  · rw [coverPart_pullForms, coverPart_ofCover, coverPart_ofCover]

end

/-! ### Obstructions -/

/-- The **parts of an element of `H¹(C, f^*TX)`**, a linear form on the differentials: linear forms
on the differentials on the curves at the vertices and on the spheres. -/
def obstructionParts : Module.Dual ℂ (tangentForms A.domain.node (L.toMap A)) ≃ₗ[ℂ]
    (∀ v : {v // ¬ L.IsPoint v}, Fin 3 → Module.Dual ℂ (regularOneForms (A.part v).node)) ×
      Module.Dual ℂ L.coverForms :=
  (L.formParts A).symm.dualMap ≪≫ₗ (Module.dualProdDualEquivDual ℂ _ _).symm ≪≫ₗ
    ((LinearMap.lsum ℂ (fun v : {v // ¬ L.IsPoint v} => Fin 3 → regularOneForms (A.part v).node)
      ℂ).symm ≪≫ₗ .piCongrRight fun v =>
        (LinearMap.lsum ℂ (fun _ : Fin 3 => regularOneForms (A.part v).node) ℂ).symm ≪≫ₗ
          .funCongrLeft ℂ _ (Equiv.addRight (2 : Fin 3))).prodCongr (.refl ℂ _)

theorem obstructionParts_apply (x : Module.Dual ℂ (tangentForms A.domain.node (L.toMap A))) :
    L.obstructionParts A x = (fun v i => x ∘ₗ L.ofVertex A v (i + 2), x ∘ₗ L.ofCover A) :=
  rfl

/-- **The torus** on the part of an obstruction at a vertex. -/
theorem neg_apply_formAction (x : Module.Dual ℂ (tangentForms A.domain.node (L.toMap A)))
    (v : {v // ¬ L.IsPoint v}) (i : Fin 3) (ω : regularOneForms (A.part v).node) :
    -x (L.formAction hL u A (L.ofVertex A v (i + 2) ω)) =
      L.weight u v i * x (L.ofVertex A v (i + 2) ω) := by
  rw [formAction_ofVertex, map_smul, map_smul, (by decide : ∀ i : Fin 3, i + 2 + 1 = i) i, neg_smul,
    neg_neg]
  rfl

variable {K : FixedMaps.TorusBundle L.genus L.numPoints}

/-- **Limits** of elements of `H¹(C, f^*TX)` are limits of their parts. -/
theorem tendsTo_obstructions_iff {A : JoinedCurve L.toCurveGraph}
    {D : ℕ → JoinedCurve L.toCurveGraph} {h : ∀ v k, (A.part v).carrier → ((D k).part v).carrier}
    (H : ∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (h v))
    (x : ∀ k, Module.Dual ℂ (tangentForms (D k).domain.node (L.toMap (D k))))
    (x₀ : Module.Dual ℂ (tangentForms A.domain.node (L.toMap A))) :
    (L.obstructions hL u).TendsTo h x x₀ ↔
      (∀ (v : {v // ¬ L.IsPoint v}) i, (hodgeBundle _ _).dual.TendsToVector (h v)
        (fun k => x k ∘ₗ L.ofVertex (D k) v (i + 2)) (x₀ ∘ₗ L.ofVertex A v (i + 2))) ∧
      ∀ φ : Module.Dual ℂ (Module.Dual ℂ L.coverForms),
        Tendsto (fun k => φ (x k ∘ₗ L.ofCover (D k))) atTop (𝓝 (φ (x₀ ∘ₗ L.ofCover A))) := by
  refine ⟨fun hx => ⟨fun v i => ?_, fun φ => ?_⟩, fun ⟨h1, h2⟩ ψ hψ θ θ₀ hθ => ?_⟩
  · refine (CurveBundle.tendsToVector_dual_iff (V := hodgeBundle _ _) (H v)).2 fun ψ hψ
      (ω : ∀ k, regularOneForms ((D (ψ k)).part v).node)
      (ω₀ : regularOneForms (A.part v).node) hω =>
        hx ψ hψ (fun k => L.ofVertex (D (ψ k)) v (i + 2) (ω k)) (L.ofVertex A v (i + 2) ω₀)
          ((L.tendsToForm_iff fun v _ => (H v).comp hψ).2 ⟨fun v' l => ?_, fun φ => ?_⟩)
    · simp only [vertexPart_ofVertex]
      obtain rfl | hv := eq_or_ne v' v
      · obtain rfl | hl := eq_or_ne l (i + 2)
        · simpa only [Pi.single_eq_same] using hω
        · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hl]
          exact (hodgeBundle _ _).tendsToVector_zero
      · simp only [Pi.single_eq_of_ne hv, Pi.zero_apply]
        exact (hodgeBundle _ _).tendsToVector_zero
    · simp only [coverPart_ofVertex, tendsto_const_nhds]
  · refine tendsto_dual_dual (W := L.coverForms) (fun η => ?_) φ
    refine hx id strictMono_id (fun k => L.ofCover (D k) η) (L.ofCover A η)
      ((L.tendsToForm_iff fun v _ => H v).2 ⟨fun v l => ?_, fun φ => ?_⟩)
    · simp only [vertexPart_ofCover]
      exact (hodgeBundle _ _).tendsToVector_zero
    · simp only [coverPart_ofCover, tendsto_const_nhds]
  · obtain ⟨h3, h4⟩ := (L.tendsToForm_iff fun v _ => (H v).comp hψ).1 hθ
    have h5 (B : JoinedCurve L.toCurveGraph)
        (y : Module.Dual ℂ (tangentForms B.domain.node (L.toMap B))) (η) :
        y η = ∑ v, ∑ l, (y ∘ₗ L.ofVertex B v l) (L.vertexPart B η v l) +
          (y ∘ₗ L.ofCover B) (L.coverPart B η) := by
      conv_lhs => rw [← L.sum_ofVertex B η]
      simp only [map_add, map_sum, LinearMap.comp_apply]
    simp only [h5]
    refine (tendsto_finsetSum _ fun v _ => tendsto_finsetSum _ fun l _ => ?_).add
      (tendsto_dual_apply (W := L.coverForms) (fun η => ?_) h4)
    · have h6 := h1 v (l + 1)
      rw [(by decide : ∀ l : Fin 3, l + 1 + 2 = l) l] at h6
      exact (CurveBundle.tendsToVector_dual_iff (V := hodgeBundle _ _) (H v)).1 h6 ψ hψ _ _ (h3 v l)
    · exact (h2 (Module.Dual.eval ℂ _ η)).comp hψ.tendsto_atTop

/-- **The spaces `H¹(C, f^*TX)`** are the fibres of a torus bundle. -/
theorem hasBundle_obstructions (hK : (CurveObjects.Representation.const L.joinedCurves
      (-(L.coverFormAction u).dualMap)).HasBundle K) :
    (L.obstructions hL u).HasBundle ((L.vertexObstructions (L.weight u)).sum K) := by
  refine ((HasBundle.pi fun v : {v // ¬ L.IsPoint v} => HasBundle.pi fun i : Fin 3 =>
    hasBundle_single L.joinedCurves v.1 (hodgeBundle _ _).dual (L.weight u v.1 i)).prod hK).congr
      L.obstructionParts
      (fun A (x : Module.Dual ℂ (tangentForms A.domain.node (L.toMap A))) => ?_)
      (fun {A _} I (x : Module.Dual ℂ (tangentForms A.domain.node (L.toMap A))) => ?_)
      fun H x x₀ => L.tendsTo_obstructions_iff hL u H x x₀
  · refine Prod.ext (funext₂ fun v i => LinearMap.ext fun ω => ?_) (LinearMap.ext fun η => ?_)
    · exact L.neg_apply_formAction hL u A x v i ω
    · exact congrArg (-x ·) (L.formAction_ofCover hL u A η)
  · refine Prod.ext (funext₂ fun v i => LinearMap.ext fun ω => ?_) (LinearMap.ext fun η => ?_)
    · exact congrArg x (L.pullForms_ofVertex I v (i + 2) ω)
    · exact congrArg x (L.pullForms_ofCover I η)

end ToricTriangulation.MapGraph

end GromovWitten
