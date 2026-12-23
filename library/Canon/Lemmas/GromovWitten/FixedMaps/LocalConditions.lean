/-
Functions with given conditions at finitely many points of a compact Riemann surface.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.PoleForms
import Canon.Lemmas.GromovWitten.Functions.Pairing
import Canon.Lemmas.GromovWitten.Hodge.Dimension

/-!
# Duality for local conditions

Let `A` be a finite set of points of a compact Riemann surface.  Functions that are meromorphic next
to the points of `A` pair with the differentials with simple poles in `A`, by the sum of the
residues of the products.  Let a space of such functions be given by conditions at the points.  A
meromorphic part is orthogonal to all differentials that are orthogonal to the space if and only if
there is a function of the surface that satisfies the conditions up to this part.

## Main definitions

* `RiemannSurface.simplePoleForms`: the differentials with simple poles in `A`.
* `RiemannSurface.meromorphicGerms`: meromorphic functions next to the points of `A`.
* `RiemannSurface.germPairing`: the sum of the residues.

## Main results

* `RiemannSurface.exists_function_of_conditions`: functions with given conditions.
* `RiemannSurface.exists_germPairing_eq`: every linear form on the differentials is a sum of
  residues.
-/

open Filter Set Topology Module StableMappingClass.Moduli TopologicalRecursion GromovWitten
open scoped Manifold

noncomputable section

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Finset X}
  {ω : atlas ℂ X → ℂ → ℂ}

/-- The differentials of a Riemann surface with simple poles in `A`. -/
abbrev simplePoleForms (A : Finset X) : Submodule ℂ (atlas ℂ X → ℂ → ℂ) :=
  poleForms (Empty.elim : Empty → X × X) A

/-- Meromorphic functions of the coordinates, each next to a point of `A`. -/
def meromorphicGerms (A : Finset X) : Submodule ℂ (X → ℂ → ℂ) where
  carrier := {g | ∀ x ∈ A, _root_.MeromorphicAt (g x) (chartAt ℂ x x)}
  zero_mem' _ _ := MeromorphicAt.const 0 _
  add_mem' hg hh x hx := (hg x hx).add (hh x hx)
  smul_mem' c _ hg x hx := (MeromorphicAt.const c _).smul (hg x hx)

variable [RiemannSurface X]

/-- Next to a point there are no points of a finite set. -/
theorem eventually_chartAt_symm_notMem {S : Set X} (hS : S.Finite) (x : X) :
    ∀ᶠ z in 𝓝[≠] chartAt ℂ x x, (chartAt ℂ x).symm z ∉ S :=
  ((tendsto_chartAt_symm_punctured x).eventually
    (nhdsNE_of_nhdsNE_sdiff_finite univ_mem hS)).mono fun _ h => h.2

omit [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] in
theorem branches_empty : branches (Empty.elim : Empty → X × X) = ∅ := by
  simp [branches, range_eq_empty]

omit [RiemannSurface X] in
theorem mem_formsOn_of_mem_simplePoleForms (hω : ω ∈ simplePoleForms A) :
    ω ∈ formsOn (A : Set X)ᶜ := by
  have h := hω.1
  rwa [branches_empty, empty_union] at h

/-- Off the set `A` a differential is analytic. -/
theorem analyticAt_of_mem_simplePoleForms (hω : ω ∈ simplePoleForms A) {e : atlas ℂ X} {z : ℂ}
    (hz : z ∈ e.1.target) (hzA : e.1.symm z ∉ A) : AnalyticAt ℂ (ω e) z :=
  (mem_formsOn_of_mem_simplePoleForms hω e e).1.analyticAt ((e.1.isOpen_inter_preimage_symm
    A.finite_toSet.isClosed.isOpen_compl).mem_nhds ⟨hz, hzA⟩)

/-- At a point of `A` a differential has at most a simple pole. -/
theorem exists_eq_div_of_mem_simplePoleForms (hω : ω ∈ simplePoleForms A) {x : X} {r : ℂ}
    (hr : HasSimpleResidue ω x r) : ∃ G : ℂ → ℂ, AnalyticAt ℂ G (chartAt ℂ x x) ∧
      G (chartAt ℂ x x) = r ∧
        ω (chartMem x) =ᶠ[𝓝[≠] chartAt ℂ x x] fun z => G z / (z - chartAt ℂ x x) := by
  refine exists_eq_div_of_tendsto ?_ hr
  filter_upwards [eventually_chartAt_symm_notMem A.finite_toSet x, mem_nhdsWithin_of_mem_nhds
    ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))] with z h1 h2
  exact (analyticAt_of_mem_simplePoleForms hω h2 h1).differentiableAt

theorem meromorphicAt_of_mem_simplePoleForms (hω : ω ∈ simplePoleForms A) {x : X} (hx : x ∈ A) :
    _root_.MeromorphicAt (ω (chartMem x)) (chartAt ℂ x x) := by
  obtain ⟨r, hr⟩ := hω.2.2 x hx
  obtain ⟨G, hG, -, h⟩ := exists_eq_div_of_mem_simplePoleForms hω hr
  exact (hG.meromorphicAt.div (by fun_prop)).congr h.symm

/-- The product of a function and a differential is meromorphic. -/
theorem meromorphicAt_mul_of_mem {g : X → ℂ → ℂ} (hg : g ∈ meromorphicGerms A)
    (hω : ω ∈ simplePoleForms A) {x : X} (hx : x ∈ A) :
    _root_.MeromorphicAt (fun z => g x z * ω (chartMem x) z) (chartAt ℂ x x) :=
  (hg x hx).mul (meromorphicAt_of_mem_simplePoleForms hω hx)

variable (A) in
/-- The sum of the residues at the points of `A` of the products of functions and a differential. -/
def germPairing : meromorphicGerms A →ₗ[ℂ] Dual ℂ (simplePoleForms A) :=
  LinearMap.mk₂ ℂ (fun g ω => ∑ x ∈ A, residue (fun z => g.1 x z * ω.1 (chartMem x) z)
    (chartAt ℂ x x))
    (fun g h ω => (Finset.sum_congr rfl fun _ hx => (congrArg (residue · _) (funext fun _ =>
      add_mul _ _ _)).trans (residue_add (meromorphicAt_mul_of_mem g.2 ω.2 hx)
        (meromorphicAt_mul_of_mem h.2 ω.2 hx))).trans Finset.sum_add_distrib)
    (fun c g ω => (Finset.sum_congr rfl fun _ hx => (congrArg (residue · _) (funext fun _ =>
      mul_assoc _ _ _)).trans (residue_const_mul (meromorphicAt_mul_of_mem g.2 ω.2 hx) c)).trans
        (Finset.mul_sum _ _ _).symm)
    (fun g ω η => (Finset.sum_congr rfl fun _ hx => (congrArg (residue · _) (funext fun _ =>
      mul_add _ _ _)).trans (residue_add (meromorphicAt_mul_of_mem g.2 ω.2 hx)
        (meromorphicAt_mul_of_mem g.2 η.2 hx))).trans Finset.sum_add_distrib)
    fun c g ω => (Finset.sum_congr rfl fun _ hx => (congrArg (residue · _) (funext fun _ =>
      mul_left_comm _ _ _)).trans (residue_const_mul (meromorphicAt_mul_of_mem g.2 ω.2 hx) c)).trans
        (Finset.mul_sum _ _ _).symm

theorem germPairing_apply (g : meromorphicGerms A) (ω : simplePoleForms A) : germPairing A g ω =
    ∑ x ∈ A, residue (fun z => g.1 x z * ω.1 (chartMem x) z) (chartAt ℂ x x) :=
  rfl

omit [RiemannSurface X] in
/-- A holomorphic differential, set to zero at the points of `A`. -/
theorem indicator_mem_simplePoleForms (hω : ω ∈ holomorphicOneForms X) :
    (fun e => (e.1.symm ⁻¹' (A : Set X)ᶜ).indicator (ω e) : atlas ℂ X → ℂ → ℂ) ∈
      simplePoleForms A := by
  refine ⟨?_, fun k => k.elim, fun x _ => ⟨0, hasSimpleResidue_indicator hω _ x⟩⟩
  rw [branches_empty, empty_union]
  refine indicator_mem_formsOn (U := univ) (fun e e' => ?_) (subset_univ _)
  simpa only [preimage_univ, inter_univ] using hω e e'

/-- The residue of the product of a holomorphic function and a differential with a simple pole. -/
theorem residue_mul_of_mem_simplePoleForms (hω : ω ∈ simplePoleForms A) {x : X} {r : ℂ}
    (hr : HasSimpleResidue ω x r) {H : ℂ → ℂ} (hH : AnalyticAt ℂ H (chartAt ℂ x x)) :
    residue (fun z => H z * ω (chartMem x) z) (chartAt ℂ x x) = H (chartAt ℂ x x) * r := by
  obtain ⟨G, hG, hGr, h⟩ := exists_eq_div_of_mem_simplePoleForms hω hr
  rw [← hGr, ← Pi.mul_apply, ← residue_div_sub (hH.mul hG)]
  refine residue_congr (h.mono fun z hz => ?_)
  simp only [hz, Pi.mul_apply, mul_div_assoc]

/-- A meromorphic differential that is zero near one point of every component is zero. -/
theorem eq_zero_of_formOrder_eq_top {T : Finset X} (hT : ∀ x : X, ∃ t ∈ T, t ∈ connectedComponent x)
    (hω : ω ∈ formsOn (A : Set X)ᶜ)
    (hA : ∀ x ∈ A, _root_.MeromorphicAt (ω (chartMem x)) (chartAt ℂ x x))
    (h : ∀ t ∈ T, formOrder ω t = ⊤) : ω = 0 := by
  have ha : ∀ x ∉ A, AnalyticAt ℂ (ω (chartMem x)) (chartAt ℂ x x) := fun x hx =>
    (hω (chartMem x) (chartMem x)).1.analyticAt (((chartMem x).1.isOpen_inter_preimage_symm
      A.finite_toSet.isClosed.isOpen_compl).mem_nhds ⟨mem_chart_target ℂ x, by
        rwa [mem_preimage, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]⟩)
  have hm : IsMeromorphicFamily ω := ⟨fun x => by
    by_cases hx : x ∈ A
    exacts [hA x hx, (ha x hx).meromorphicAt], fun e e' => (hω e e').2.2⟩
  have hc : IsClopen {y | formOrder ω y = ⊤} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun y hy => ?_⟩,
      isOpen_iff_mem_nhds.2 fun y hy => (hm.eventually_formOrder y).1 hy⟩
    filter_upwards [(hm.eventually_formOrder y).2 hy] with z hz hzy
    obtain rfl | hne := eq_or_ne z y
    · exact hy hzy
    · exact WithTop.top_ne_zero (hzy.symm.trans (hz hne))
  funext e z
  by_cases hz : z ∈ e.1.target ∧ e.1.symm z ∉ A
  · set x := e.1.symm z
    obtain ⟨t, ht, htx⟩ := hT x
    have hx : formOrder ω x = ⊤ := hc.connectedComponent_subset (h t ht)
      (connectedComponent_eq htx ▸ mem_connectedComponent)
    have h0 := ((ha x hz.2).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (continuousAt_const (y := (0 : ℂ)))).1 (meromorphicOrderAt_eq_top_iff.1 hx)
    rw [(hω (chartMem x) e).2.2 z ⟨hz.1, mem_chart_source ℂ x⟩]
    exact mul_eq_zero_of_left h0.self_of_nhds _
  · exact (hω e e).2.1 hz

variable [CompactSpace X]

/-- **Functions with given germs** at the points of `A`: germs whose pairing with all differentials
with simple poles is zero are those of a function, up to functions that vanish at the points. -/
theorem exists_function_of_germPairing_eq_zero {g : meromorphicGerms A} (h : germPairing A g = 0) :
    ∃ f : X → ℂ, (∀ x ∉ A, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) ∧ ∀ x ∈ A, ∃ H : ℂ → ℂ,
      AnalyticAt ℂ H (chartAt ℂ x x) ∧ H (chartAt ℂ x x) = 0 ∧
        f ∘ (chartAt ℂ x).symm =ᶠ[𝓝[≠] chartAt ℂ x x] fun z => g.1 x z + H z := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ X
  obtain ⟨f, -, hfd, hfp⟩ := (exists_principalParts_iff (P := ((↑) : A → X)) Subtype.val_injective
    (p := fun x => g.1 x) fun x => g.2 x x.2).2 fun θ hθ => by
      have hθA := indicator_mem_simplePoleForms (A := A) hθ
      have hev : ∀ x : X, (fun z => g.1 x z * θ (chartMem x) z) =ᶠ[𝓝[≠] chartAt ℂ x x] fun z =>
          g.1 x z * ((chartMem x).1.symm ⁻¹' (A : Set X)ᶜ).indicator (θ (chartMem x)) z :=
        fun x => by
          filter_upwards [eventually_chartAt_symm_notMem A.finite_toSet x] with z hz
          rw [indicator_of_mem (show z ∈ (chartMem x).1.symm ⁻¹' (A : Set X)ᶜ from hz)]
      have hm : ∀ x : A, _root_.MeromorphicAt (fun z => g.1 x z * θ (chartMem (x : X)) z)
          (chartAt ℂ (x : X) x) := fun x =>
        (meromorphicAt_mul_of_mem g.2 hθA x.2).congr (hev x).symm
      filter_upwards [eventually_all.2 fun x => hasCircleResidue_residue (hm x)] with r hr
      rw [Finset.sum_congr rfl fun x _ => (hr x).2, ← Finset.mul_sum]
      refine mul_eq_zero_of_right _ ((Finset.sum_congr rfl fun (x : A) _ =>
        residue_congr (hev x)).trans ?_)
      have h0 := LinearMap.congr_fun h ⟨_, hθA⟩
      rw [germPairing_apply, LinearMap.zero_apply, ← Finset.sum_coe_sort] at h0
      exact h0
  choose H hH hfH using hfp
  replace hfH : ∀ x (hx : x ∈ A), f ∘ (chartAt ℂ x).symm =ᶠ[𝓝[≠] chartAt ℂ x x]
      fun z => g.1 x z + H ⟨x, hx⟩ z := fun x hx => hfH ⟨x, hx⟩
  have hfA : ∀ x ∉ A, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := fun x hx =>
    hfd x (by rwa [Subtype.range_coe])
  have hoff : ∀ x ∉ A, ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y := fun x hx => by
    filter_upwards [A.finite_toSet.isClosed.isOpen_compl.mem_nhds hx] with y hy using hfA y hy
  -- the values are orthogonal to all residues
  have key : ∀ (ω : simplePoleForms A) (r : X → ℂ), (∀ x ∈ A, HasSimpleResidue ω.1 x (r x)) →
      ∑ x : A, H x (chartAt ℂ (x : X) x) * r x = 0 := fun ω r hr => by
    have hsum := sum_residueAt_eq_zero A (θ := fun e z => f (e.1.symm z) * ω.1 e z)
      (fun e z hz hzA => (analyticAt_comp_symm e hz (hoff _ hzA)).mul
        (analyticAt_of_mem_simplePoleForms ω.2 hz hzA))
      (fun e e' z hz _ => by simp only [symm_transition e e' hz, (ω.2.1 e e').2.2 z hz, mul_assoc])
      fun x hx => by
        refine (((g.2 x hx).add (hH ⟨x, hx⟩).meromorphicAt).congr (hfH x hx).symm).mul
          (meromorphicAt_of_mem_simplePoleForms ω.2 hx)
    have h0 := LinearMap.congr_fun h ω
    rw [germPairing_apply, LinearMap.zero_apply] at h0
    rw [← Finset.sum_coe_sort] at hsum h0
    rw [← hsum, eq_comm]
    refine (Finset.sum_congr rfl fun x _ => ?_).trans (Finset.sum_add_distrib.trans
      ((congrArg (· + _) h0).trans (zero_add _)))
    have hHω : _root_.MeromorphicAt (fun z => H x z * ω.1 (chartMem (x : X)) z)
        (chartAt ℂ (x : X) x) :=
      (hH x).meromorphicAt.mul (meromorphicAt_of_mem_simplePoleForms ω.2 x.2)
    rw [← residue_mul_of_mem_simplePoleForms ω.2 (hr x x.2) (hH x),
      ← residue_add (meromorphicAt_mul_of_mem g.2 ω.2 x.2) hHω]
    refine residue_congr ((hfH x x.2).mono fun z hz => ?_)
    exact (congrArg (· * _) hz).trans (add_mul _ _ _)
  -- so they are equal on every component
  have hcomp : ∀ x y : A, ConnectedComponents.mk (x : X) = ConnectedComponents.mk (y : X) →
      H x (chartAt ℂ (x : X) x) = H y (chartAt ℂ (y : X) y) := fun x y hxy => by
    obtain ⟨ω, hω⟩ := exists_hasPoles_single_sub_single A.finite_toSet x.2 y.2 hxy
    have h1 := key ⟨ω, by rw [branches_empty, empty_union]; exact hω.isForm, fun k => k.elim,
      fun z hz => ⟨_, hω.hasSimpleResidue z hz⟩⟩ _ fun z hz => hω.hasSimpleResidue z hz
    simp only [Pi.sub_apply, Pi.single_apply, Subtype.coe_inj, mul_sub, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    exact sub_eq_zero.1 h1
  set c : ConnectedComponents X → ℂ := fun K =>
    if hK : ∃ x : A, ConnectedComponents.mk (x : X) = K then
      H hK.choose (chartAt ℂ (hK.choose : X) hK.choose) else 0
  have hc : ∀ x : A, c (ConnectedComponents.mk (x : X)) = H x (chartAt ℂ (x : X) x) := fun x => by
    have hK : ∃ y : A, ConnectedComponents.mk (y : X) = ConnectedComponents.mk (x : X) := ⟨x, rfl⟩
    exact (dif_pos hK).trans (hcomp _ _ hK.choose_spec)
  have hloc : ∀ x : X, ∀ᶠ y in 𝓝 x, c (ConnectedComponents.mk y) = c (ConnectedComponents.mk x) :=
    fun x => eventually_of_mem (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      fun y hy => congrArg c (ConnectedComponents.coe_eq_coe'.2 hy)
  refine ⟨fun x => f x - c (ConnectedComponents.mk x), fun x hx => (hfA x hx).sub
    ((mdifferentiableAt_const (c := c (ConnectedComponents.mk x))).congr_of_eventuallyEq (hloc x)),
    fun x hx => ⟨fun z => H ⟨x, hx⟩ z - H ⟨x, hx⟩ (chartAt ℂ x x),
      (hH ⟨x, hx⟩).sub analyticAt_const, sub_self _, ?_⟩⟩
  have hcont := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
  rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at hcont
  filter_upwards [hfH x hx, mem_nhdsWithin_of_mem_nhds (hcont.eventually (hloc x))] with z h1 h2
  simp only [Function.comp_apply] at h1 ⊢
  rw [h1, h2, hc ⟨x, hx⟩, add_sub_assoc]

/-- The differentials with simple poles in a finite set form a space of finite dimension. -/
instance : FiniteDimensional ℂ (simplePoleForms A) := by
  set R := poleResidues (Empty.elim : Empty → X × X) (A : Set X)
  have h1 : Module.Finite ℂ (LinearMap.ker R) := by
    rw [← range_toPoleForms A.finite_toSet (by rw [branches_empty]; exact empty_disjoint _)]
    infer_instance
  have h2 : Module.Finite ℂ (simplePoleForms A ⧸ LinearMap.ker R) :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange _).symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker R)

/-- **Duality for local conditions.** -/
theorem exists_function_of_conditions {W : Submodule ℂ (meromorphicGerms A)}
    (hW : ∀ w : meromorphicGerms A, (∀ x ∈ A, ∃ H : ℂ → ℂ, AnalyticAt ℂ H (chartAt ℂ x x) ∧
      H (chartAt ℂ x x) = 0 ∧ w.1 x =ᶠ[𝓝[≠] chartAt ℂ x x] H) → w ∈ W) {g : meromorphicGerms A}
    (hg : ∀ ω, (∀ w ∈ W, germPairing A w ω = 0) → germPairing A g ω = 0) :
    ∃ f : X → ℂ, (∀ x ∉ A, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) ∧ ∃ w ∈ W, ∀ x ∈ A,
        f ∘ (chartAt ℂ x).symm =ᶠ[𝓝[≠] chartAt ℂ x x] fun z => g.1 x z + w.1 x z := by
  have : FiniteDimensional ℂ (W.map (germPairing A)) :=
    FiniteDimensional.finiteDimensional_submodule _
  have h1 : germPairing A g ∈ W.map (germPairing A) := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W.map (germPairing A)),
      Submodule.mem_dualAnnihilator]
    refine fun ω hω => hg ω fun w hw => ?_
    exact (Submodule.mem_dualCoannihilator _).1 hω _ (Submodule.mem_map_of_mem hw)
  obtain ⟨w, hw, hwg⟩ := h1
  obtain ⟨f, hf, hfA⟩ := exists_function_of_germPairing_eq_zero (g := g - w) (by
    rw [map_sub, hwg, sub_self])
  choose! H hH hH0 hfH using hfA
  have hHg : H ∈ meromorphicGerms A := fun x hx => (hH x hx).meromorphicAt
  refine ⟨f, hf, ⟨H, hHg⟩ - w, W.sub_mem (hW _ fun x hx => ⟨H x, hH x hx, hH0 x hx, .rfl⟩) hw,
    fun x hx => (hfH x hx).mono fun z hz => hz.trans ?_⟩
  simp only [AddSubgroupClass.coe_sub, Pi.sub_apply]
  ring

/-- **Germs with given pairings** at points that meet all components. -/
theorem exists_germPairing_eq {T : Finset X} (hT : ∀ x : X, ∃ t ∈ T, t ∈ connectedComponent x)
    (hTA : T ⊆ A) (p : Dual ℂ (simplePoleForms A)) :
    ∃ g : meromorphicGerms A, (∀ x ∉ T, g.1 x = 0) ∧ germPairing A g = p := by
  classical
  let W : Submodule ℂ (meromorphicGerms A) :=
    { carrier := {g | ∀ x ∉ T, g.1 x = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hg hh x hx => by simp [hg x hx, hh x hx]
      smul_mem' := fun c g hg x hx => by simp [hg x hx] }
  have : FiniteDimensional ℂ (W.map (germPairing A)) :=
    FiniteDimensional.finiteDimensional_submodule _
  have h1 : p ∈ W.map (germPairing A) := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W.map (germPairing A)),
      Submodule.mem_dualAnnihilator]
    refine fun ω hω => ?_
    rw [Submodule.mem_dualCoannihilator] at hω
    suffices h : ω = 0 by rw [h, map_zero]
    refine Subtype.ext (eq_zero_of_formOrder_eq_top hT (mem_formsOn_of_mem_simplePoleForms ω.2)
      (fun x => meromorphicAt_of_mem_simplePoleForms ω.2) fun t ht => ?_)
    have hm := meromorphicAt_of_mem_simplePoleForms ω.2 (hTA ht)
    by_contra hne
    obtain ⟨G, hG, hG0, hGω⟩ := (meromorphicOrderAt_ne_top_iff hm).1 hne
    set c := chartAt ℂ t t
    set n := (meromorphicOrderAt (ω.1 (chartMem t)) c).untop₀
    have hg : (Pi.single t fun z => (z - c) ^ (-n - 1) : X → ℂ → ℂ) ∈ meromorphicGerms A :=
      fun x hx => by
        obtain rfl | hxt := eq_or_ne x t
        · rw [Pi.single_eq_same]
          fun_prop
        · rw [Pi.single_eq_of_ne hxt]
          exact MeromorphicAt.const 0 _
    have h0 := hω _ ⟨⟨_, hg⟩,
      fun x hx => Pi.single_eq_of_ne (ne_of_mem_of_not_mem ht hx).symm _, rfl⟩
    rw [germPairing_apply, Finset.sum_eq_single_of_mem t (hTA ht) fun x _ hxt => ?_] at h0
    · refine hG0 ?_
      rw [← residue_div_sub hG, ← h0]
      refine residue_congr ?_
      filter_upwards [hGω, self_mem_nhdsWithin] with z hz hzc
      have hzc' : z - c ≠ 0 := sub_ne_zero.2 hzc
      rw [hz, Pi.single_eq_same, smul_eq_mul, ← mul_assoc, ← zpow_add₀ hzc']
      rw [show -n - 1 + n = -1 by ring, zpow_neg_one, div_eq_inv_mul]
    · simp only [Pi.single_eq_of_ne hxt, Pi.zero_apply, zero_mul]
      exact residue_eq_zero_of_analyticAt analyticAt_const
  obtain ⟨g, hg, hgp⟩ := h1
  exact ⟨g, hg, hgp⟩

end RiemannSurface
