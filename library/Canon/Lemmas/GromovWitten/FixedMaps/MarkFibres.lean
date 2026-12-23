/-
The bundle of the obstructions with discs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ClassFibres
import Canon.Lemmas.GromovWitten.FixedMaps.DiscForms
import Canon.Lemmas.GromovWitten.FixedMaps.DiscResidues
import Canon.Lemmas.GromovWitten.FixedMaps.RegularMarkForms

/-!
# The bundle of the obstructions with discs

The differentials with values in a pulled back line bundle that may have poles at the marked points
for the discs are sums of regular ones and of chosen ones with given residues.  So the bundle of the
dual spaces is that of the obstructions and one line for every free residue.

## Main results

* `GromovWitten.FixedMaps.TorusBundle.HasFibres.markObstructions`: the bundle.
-/

open Filter Function Set Topology RiemannSurface GromovWitten.TorusKnotBrane
  StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- If a vector space is the sum of another one and of the lines of some vectors, then so is its
dual space. -/
theorem exists_dual_equiv {κ W M : Type*} [Fintype κ] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup M] [Module ℂ M] {f : W →ₗ[ℂ] M} {σ : κ → M}
    (h : Bijective (f.coprod (Fintype.linearCombination ℂ σ))) :
    ∃ E : Module.Dual ℂ M ≃ₗ[ℂ] Module.Dual ℂ W × (κ → ℂ),
      ∀ x, E x = (x ∘ₗ f, fun j => x (σ j)) := by
  have h0 (x : Module.Dual ℂ M) (c : κ → ℂ) :
      x (Fintype.linearCombination ℂ σ c) = ∑ j, c j * x (σ j) := by
    simp [Fintype.linearCombination_apply]
  refine ⟨.ofBijective { toFun := fun x => (x ∘ₗ f, fun j => x (σ j))
                         map_add' := fun _ _ => rfl
                         map_smul' := fun _ _ => rfl }
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => LinearMap.ext fun y => ?_, fun ⟨y, c⟩ => ?_⟩,
      fun _ => rfl⟩
  · obtain ⟨p, rfl⟩ := h.2 y
    have h1 : x (f p.1) = 0 := LinearMap.congr_fun (congrArg Prod.fst hx) p.1
    have h2 (j) : x (σ j) = 0 := congrFun (congrArg Prod.snd hx) j
    simp [h0, h1, h2]
  · classical
    set E := LinearEquiv.ofBijective _ h
    have hf (w) : E.symm (f w) = (w, 0) := E.symm_apply_eq.2 (by simp [E])
    have hσ (j) : E.symm (σ j) = (0, Pi.single j 1) := E.symm_apply_eq.2 (by simp [E])
    refine ⟨(y.coprod (Fintype.linearCombination ℂ c)) ∘ₗ E.symm.toLinearMap, Prod.ext
      (LinearMap.ext fun w => ?_) (funext fun j => ?_)⟩
    · simp [hf]
    · simp [hσ]

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

/-- The convergence of differentials on curves depends only on the points that are not special. -/
theorem _root_.GromovWitten.IsNearLimit.tendsToForm_congr {g n : ℕ} {C : StableNodalCurve g n}
    {D : ℕ → StableNodalCurve g n} {h : ∀ k, C.carrier → (D k).carrier} (H : IsNearLimit C D h)
    {θ θ' : ∀ k, atlas ℂ (D k).carrier → ℂ → ℂ} {θ₀ θ₀' : atlas ℂ C.carrier → ℂ → ℂ}
    (hθ : TendsToForm atTop h (range (specialPoint C)) θ θ₀)
    (h1 : ∀ k, ∀ x ∉ range (specialPoint (D k)), θ k ⟨_, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x) =
      θ' k ⟨_, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x))
    (h2 : ∀ x ∉ range (specialPoint C), θ₀ ⟨_, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x) =
      θ₀' ⟨_, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x)) :
    TendsToForm atTop h (range (specialPoint C)) θ' θ₀' := fun x hx z r φ hxz hz y hy => by
  rw [coefficient_apply, ← h2 x hx]
  refine (hθ x hx z r φ hxz hz y hy).congr' ?_
  filter_upwards [H.eventually_notMem_special hx hy] with k hk
  exact congrArg (· * _) (h1 k _ hk)

variable {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m} {l : ℤ}
  {φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier}

/-- Regular differentials converge also as differentials with poles. -/
theorem tendsToMarkForm_toDiscForms_iff
    (hφ : ∀ v, ¬ IsPoint Γ m v → IsNearLimit (A.part v) (fun k => (D k).part v) (φ v))
    {θ : ∀ k, lineForms (D k).map.curve.node (D k).map.toFun l}
    {θ₀ : lineForms A.map.curve.node A.map.toFun l} :
    TendsToMarkForm φ (fun k => (D k).map.toDiscForms l (θ k)) (A.map.toDiscForms l θ₀) ↔
      TendsToLineForm φ θ θ₀ := by
  have h1 (A : AssembledMap Γ m) (θ : lineForms A.map.curve.node A.map.toFun l) {v : Fin a ⊕ Fin b}
      (hv : ¬ IsPoint Γ m v) (x) (hx : x ∉ range (specialPoint (A.part v))) :
      pullForm (A.curve v) ((A.map.toDiscForms l θ).1 v.isRight) ⟨_, chart_mem_atlas ℂ x⟩
        (chartAt ℂ x x) = pullForm (A.curve v) (θ.1 v.isRight) ⟨_, chart_mem_atlas ℂ x⟩
          (chartAt ℂ x x) := by
    refine pullForm_congr fun e' he' => StableMap.toDiscForms_apply θ ?_
    rw [e'.1.left_inv he', (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    exact fun h => A.curve_notMem_poles hv hx (.inr h)
  have h2 (A : AssembledMap Γ m) (θ : lineForms A.map.curve.node A.map.toFun l) (i : Fin e) {z : ℂ}
      (hz : z ≠ 0) : pullForm (A.cover i) ((A.map.toDiscForms l θ).1 false)
        ⟨chartZero, chartZero_mem_atlas⟩ z = pullForm (A.cover i) (θ.1 false)
          ⟨chartZero, chartZero_mem_atlas⟩ z := by
    refine pullForm_congr fun e' he' => StableMap.toDiscForms_apply θ ?_
    rw [e'.1.left_inv he']
    exact fun h => hz (OnePoint.coe_injective (A.eq_zero_of_cover_mem_discMarks h))
  constructor
  · exact fun H => ⟨fun v hv => (hφ v hv).tendsToForm_congr (H.curve v hv)
      (fun k => h1 (D k) (θ k) hv) (h1 A θ₀ hv), fun i z hz => by
        simpa only [h2 _ _ i hz] using H.cover i z hz⟩
  · exact fun H => ⟨fun v hv => (hφ v hv).tendsToForm_congr (H.curve v hv)
      (fun k x hx => (h1 (D k) (θ k) hv x hx).symm) fun x hx => (h1 A θ₀ hv x hx).symm,
        fun i z hz => by simpa only [h2 _ _ i hz] using H.cover i z hz⟩

/-- Linear combinations of converging differentials converge. -/
theorem TendsToMarkForm.sub_linearCombination {κ : Type*} [Fintype κ]
    {θ : ∀ k, markForms (D k).map.curve.node (D k).map.toFun l (discMarks (D k).map)}
    {θ₀ : markForms A.map.curve.node A.map.toFun l (discMarks A.map)} (H : TendsToMarkForm φ θ θ₀)
    {σ : κ → ∀ k, markForms (D k).map.curve.node (D k).map.toFun l (discMarks (D k).map)}
    {σ₀ : κ → markForms A.map.curve.node A.map.toFun l (discMarks A.map)}
    (hσ : ∀ i, TendsToMarkForm φ (σ i) (σ₀ i)) {c : κ → ℕ → ℂ} {c₀ : κ → ℂ}
    (hc : ∀ i, Tendsto (c i) atTop (𝓝 (c₀ i))) :
    TendsToMarkForm φ
      (fun k => θ k - Fintype.linearCombination ℂ (fun i => σ i k) fun i => c i k)
      (θ₀ - Fintype.linearCombination ℂ σ₀ c₀) := by
  have h1 (A : AssembledMap Γ m)
      (θ : markForms A.map.curve.node A.map.toFun l (discMarks A.map))
      (σ : κ → markForms A.map.curve.node A.map.toFun l (discMarks A.map)) (c : κ → ℂ) (b : Bool) :
      (θ - Fintype.linearCombination ℂ σ c).1 b = θ.1 b - ∑ i, c i • (σ i).1 b := by
    rw [Fintype.linearCombination_apply, Submodule.coe_sub, Submodule.coe_sum, Pi.sub_apply,
      Finset.sum_apply]
    rfl
  refine ⟨fun v hv x hx z r ψ hxz hz y hy => ?_, fun i z hz => ?_⟩
  · simp only [h1, map_sub, map_sum, map_smul]
    exact (H.curve v hv x hx z r ψ hxz hz y hy).sub (tendsto_finsetSum _ fun i _ =>
      (hc i).smul ((hσ i).curve v hv x hx z r ψ hxz hz y hy))
  · simp only [h1, map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
    exact (H.cover i z hz).sub (tendsto_finsetSum _ fun j _ => (hc j).smul ((hσ j).cover i z hz))

namespace AssembledMap

variable (A)

/-- A marked point for a disc is a point at its vertex. -/
theorem discMark_mem_vertexSet (j : Fin h) :
    A.map.curve.mark (j.castAdd n) ∈ vertexSet Γ m A.curve A.cover (.inl (Γ.leg j)) := by
  have hj : slotVertex Γ m (.inr (j.castAdd n)) = .inl (Γ.leg j) := by simp [slotVertex]
  rw [← hj]
  by_cases hv : IsPoint Γ m (slotVertex Γ m (.inr (j.castAdd n)))
  · obtain ⟨s, hs⟩ := A.isAssembly.exists_slotVertex_eq hv
    exact .inr ⟨s, hs, (A.isAssembly.mark_cover _ s hs.symm (hs ▸ hv)).symm⟩
  · obtain ⟨x, hx, hy⟩ := exists_getElem?_slots (Γ := Γ) (m := m) (.inr (j.castAdd n))
    rw [A.isAssembly.length_slots _ hv] at hx
    exact .inl ⟨hv, _, (A.isAssembly.mark_curve _ ⟨x, hx⟩ _ hv hy).symm⟩

/-- **The residue theorem at a vertex**: if there are sections with a given value at the vertex, the
residues at the discs there add up to zero. -/
theorem sum_discResidue (hl : e = 0 ∨ 0 < l)
    (θ : markForms A.map.curve.node A.map.toFun (-l) (discMarks A.map)) (v : Fin a) :
    ∑ j with Γ.leg j = v, A.discResidue (-l) j θ = 0 := by
  classical
  obtain ⟨σ, hσ⟩ := (A.isAssembly.bijective_sectionCoordinates hl).2 (Pi.single (.inl v) 1, 0)
  have h1 (j : Fin h) : σ.1 false (A.map.curve.mark (j.castAdd n)) =
      if Γ.leg j = v then 1 else 0 := by
    refine (A.isAssembly.sectionValue_eq σ (A.discMark_mem_vertexSet j)).symm.trans
      ((congrFun (congrArg Prod.fst hσ) _).trans ?_)
    simp [Pi.single_apply]
  set T : Finset A.map.curve.carrier := Finset.univ.image fun j : Fin h =>
    A.map.curve.mark (j.castAdd n)
  have hT : (T : Set A.map.curve.carrier) = discMarks A.map := by simp [T]
  have hc := A.map.mdifferentiable.continuous
  have h2 : σ.1 ∈ polarSections A.map.curve.node A.map.toFun l ∅ :=
    ((lineSections_eq_inf hc (disjoint_empty ∅)).le σ.2).1
  have h3 := sum_residueAt_markProduct hc A.map.toFun_node A.map.curve.injective_branch
    (hT ▸ A.map.disjoint_discMarks) hT.ge (polarSections_mono (empty_subset _) h2) θ.2
  rw [Finset.sum_image fun i _ j _ hij => Fin.castAdd_injective _ _
    (A.map.curve.injective_mark hij)] at h3
  rw [Finset.sum_filter]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans h3
  rw [residueAt_markProduct hc (finite_range _) finite_empty h2 θ.2 (notMem_empty _)
    (by rw [A.toFun_discMarks ⟨j, rfl⟩]; exact OnePoint.coe_ne_infty _)
    (A.hasSimpleResidue_discResidue θ j), h1]
  split_ifs <;> simp

section

variable (hl : e = 0 ∨ l ≠ 0)
  {σ : {j // IsFreeDisc Γ l j} → markForms A.map.curve.node A.map.toFun (-l) (discMarks A.map)}
  (hσ : ∀ i j : {j // IsFreeDisc Γ l j}, i ≠ j → A.discResidue (-l) i (σ j) = 0)
  (hσ' : ∀ j : {j // IsFreeDisc Γ l j}, A.discResidue (-l) j (σ j) = 1)

include hσ hσ'

/-- The residues of a combination of the chosen differentials. -/
theorem discResidue_linearCombination [Fintype {j // IsFreeDisc Γ l j}]
    (c : {j // IsFreeDisc Γ l j} → ℂ) (i : {j // IsFreeDisc Γ l j}) :
    A.discResidue (-l) i (Fintype.linearCombination ℂ σ c) = c i := by
  rw [Fintype.linearCombination_apply, map_sum, Finset.sum_eq_single i]
  · rw [map_smul, hσ', smul_eq_mul, mul_one]
  · exact fun j _ hj => by rw [map_smul, hσ i j hj.symm, smul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

include hl

/-- A differential with poles is regular up to a combination of the chosen ones. -/
theorem exists_toDiscForms_sub [Fintype {j // IsFreeDisc Γ l j}]
    (θ : markForms A.map.curve.node A.map.toFun (-l) (discMarks A.map)) :
    ∃ ρ, A.map.toDiscForms (-l) ρ = θ - Fintype.linearCombination ℂ σ fun j =>
      A.discResidue (-l) j θ := by
  refine LinearMap.mem_range.1 (A.map.mem_range_toDiscForms.2 fun i => ?_)
  have h1 (j) (hj : IsFreeDisc Γ l j) : A.discResidue (-l) j (θ - Fintype.linearCombination ℂ σ
      fun j => A.discResidue (-l) j θ) = 0 := by
    rw [map_sub, A.discResidue_linearCombination hσ hσ' _ ⟨j, hj⟩, sub_self]
  by_cases hi : IsFreeDisc Γ l i
  · exact h1 i hi
  · have hi' := not_or.1 hi
    have h0 := hi'.1
    rw [← A.sum_discResidue (l := l) (by omega) _ (Γ.leg i)]
    refine (Finset.sum_eq_single_of_mem i (by simp) fun j hj hji => h1 j (.inr ⟨i, ?_, ?_⟩)).symm
    · by_contra hij
      exact hi'.2 ⟨j, lt_of_le_of_ne (not_lt.1 hij) hji, (Finset.mem_filter.1 hj).2⟩
    · exact (Finset.mem_filter.1 hj).2.symm

/-- **The differentials with poles** are sums of regular ones and of chosen ones with given
residues. -/
theorem bijective_coprod_discForms [Fintype {j // IsFreeDisc Γ l j}] :
    Bijective ((A.map.toDiscForms (-l)).coprod (Fintype.linearCombination ℂ σ)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨ρ, c⟩ h => ?_, fun θ => ?_⟩
  · rw [LinearMap.coprod_apply] at h
    have hc : c = 0 := funext fun i => by
      have h1 : A.discResidue (-l) i (A.map.toDiscForms (-l) ρ) = 0 :=
        A.map.mem_range_toDiscForms.1 ⟨ρ, rfl⟩ i
      rw [← A.discResidue_linearCombination hσ hσ' c i, ← zero_add (A.discResidue _ _ _), ← h1,
        ← map_add, h, map_zero]
      rfl
    subst hc
    rw [map_zero, add_zero] at h
    exact Prod.ext (A.map.toDiscForms_injective _ (h.trans (map_zero _).symm)) rfl
  · obtain ⟨ρ, hρ⟩ := A.exists_toDiscForms_sub hl hσ hσ' θ
    exact ⟨(ρ, _), (congrArg (· + _) hρ).trans (sub_add_cancel _ _)⟩

end

end AssembledMap

open Classical in
/-- **The bundle of the obstructions with discs** is that of the obstructions and one line for every
free residue. -/
theorem TorusBundle.HasFibres.markObstructions {t w : ℂ} {l : ℤ} (hl : e = 0 ∨ l ≠ 0)
    {B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}
    (hB : B.HasFibres (.obstructions Γ m t w l)) :
    (B.sum (.pi fun j : {j // IsFreeDisc Γ l j} => .line (.inl (Γ.leg j)) w)).HasFibres
      (.markObstructions Γ m t w l) := by
  choose σ h1 h2 h3 h4 using fun j : {j // IsFreeDisc Γ l j} => exists_discForm (m := m) j.2
  have hσ (A : AssembledMap Γ m) (i j : {j // IsFreeDisc Γ l j}) (h : i ≠ j) :
      A.discResidue (-l) i (σ j A) = 0 := (h1 j A).2 i i.2 fun h' => h (Subtype.ext h')
  have hσ' (A : AssembledMap Γ m) (j : {j // IsFreeDisc Γ l j}) :
      A.discResidue (-l) j (σ j A) = 1 := (h1 j A).1
  choose E hE using fun A : AssembledMap Γ m =>
    exists_dual_equiv (A.bijective_coprod_discForms hl (hσ A) (hσ' A))
  obtain ⟨ε, e1, e2, e3⟩ := hB.sum (.pi fun j : {j // IsFreeDisc Γ l j} =>
    TorusBundle.hasFibres_line Γ m (.inl (Γ.leg j)) w)
  let F : NaturalRepresentation Γ m := (NaturalRepresentation.obstructions Γ m t w l).prod
    (.pi fun _ : {j // IsFreeDisc Γ l j} => .line Γ m w)
  refine ⟨fun A => E A ≪≫ₗ ε A, fun A x => (congrArg (ε A) ((hE A _).trans (Eq.trans ?_
      (congrArg (F.action A) (hE A x)).symm))).trans (e1 A (E A x)),
    fun {A A'} I x => (congrArg (ε A') ((hE A' _).trans (Eq.trans ?_
      (congrArg (F.map I) (hE A x)).symm))).trans (e2 I (E A x)),
    fun {A D φ} H x x₀ => Iff.trans (Iff.trans ?_ (iff_of_eq (congrArg₂ (F.TendsTo φ)
      (funext fun k => (hE (D k) (x k)).symm) (hE A x₀).symm))) (e3 H _ _)⟩
  · change Module.Dual ℂ (markForms A.map.curve.node A.map.toFun (-l) (discMarks A.map)) at x
    refine Prod.ext (LinearMap.ext fun θ => ?_) (funext fun j => ?_)
    · exact congrArg (-x ·) (A.markAction_toDiscForms t (-w) θ)
    · refine (congrArg (-x ·) (h2 j A t (-w))).trans ?_
      rw [map_smul, neg_smul, neg_neg]
      rfl
  · change Module.Dual ℂ (markForms A.map.curve.node A.map.toFun (-l) (discMarks A.map)) at x
    refine Prod.ext (LinearMap.ext fun θ => ?_) (funext fun j => ?_)
    · exact congrArg x (I.isIso.pullMarkForms_toDiscForms θ)
    · exact congrArg x (h3 j I)
  · refine ⟨fun hx => ⟨fun ψ hψ θ θ₀ hθ => ?_, fun j => ?_⟩, fun hx ψ hψ θ θ₀ hθ => ?_⟩
    · exact hx ψ hψ _ _ ((tendsToMarkForm_toDiscForms_iff fun v _ => (H v).comp hψ).2 hθ)
    · exact hx id strictMono_id _ _ (h4 j H)
    · have H' (v) := (H v).comp hψ
      choose ρ hρ using fun (A : AssembledMap Γ m) θ => A.exists_toDiscForms_sub hl (hσ A) (hσ' A) θ
      have hr (j) := hθ.tendsto_discResidue H' j
      have h5 := hx.1 ψ hψ (fun k => ρ _ (θ k)) (ρ _ θ₀)
        ((tendsToMarkForm_toDiscForms_iff fun v _ => H' v).1 (by
          simp only [hρ]
          exact hθ.sub_linearCombination (fun j => h4 j H') fun j => hr j))
      have h6 := h5.add (tendsto_finsetSum Finset.univ fun j _ => (hr j.1).mul
        ((hx.2 j).comp hψ.tendsto_atTop))
      have h7 (A : AssembledMap Γ m) (x : Module.Dual ℂ (markForms A.map.curve.node A.map.toFun (-l)
          (discMarks A.map))) (θ) :
          x (A.map.toDiscForms (-l) (ρ A θ)) + ∑ j : {j // IsFreeDisc Γ l j},
            A.discResidue (-l) j θ * x (σ j A) = x θ := by
        rw [hρ, map_sub, Fintype.linearCombination_apply, map_sum, sub_add_eq_add_sub,
          sub_eq_iff_eq_add]
        exact congrArg _ (Finset.sum_congr rfl fun j _ => (map_smul x _ _).symm)
      exact (h7 A x₀ θ₀) ▸ h6.congr fun k => h7 _ (x (ψ k)) (θ k)

end GromovWitten.FixedMaps
