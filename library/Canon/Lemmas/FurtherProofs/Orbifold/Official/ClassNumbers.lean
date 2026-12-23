/-
The numbers of official trajectories on one marked bundle.
-/
import Canon.Lemmas.GaugeAnalysis.WebCriticalClass
import Canon.Lemmas.GaugeAnalysis.WebGradientPlane
import Canon.Lemmas.GaugeAnalysis.WebTrajectoryClass
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Orbits
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Classes
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TrajectoryIndex

/-!
# Numbers of trajectories

Official trajectories run on all marked bundles and are counted up to isomorphism.  If the critical
connections have no automorphisms, each has exactly one representative which starts at a given
critical connection.  So the numbers are sums of those over the orbifold.

## Main definition

* `IsQuotient d D p Γ`: a part of a complex which is the quotient of a complex by a group.

## Main results

* `finite_unparametrisedTrajectory`: finitely many trajectories.
* `card_unparametrisedTrajectory`: the numbers of trajectories.
* `exists_isQuotient`: the official complex of one bundle.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection GaugeAnalysis.Marking
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)
open FurtherProofs.InstantonKnot (pathForm)

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Sums

variable {X C : Type*}

/-- The values of a sum of multiples of generators. -/
private theorem finsum_single_apply {n : C → ZMod 2} (h : (Function.support n).Finite) (z : C) :
    (∑ᶠ y, Finsupp.single y (n y)) z = n z := by
  have h1 : (Function.support fun y => Finsupp.single y (n y)).Finite := h.subset fun y hy h0 =>
    hy ((congrArg (Finsupp.single y) h0).trans (Finsupp.single_zero y))
  refine ((Finsupp.applyAddHom z).map_finsum h1).trans
    ((finsum_eq_single _ z fun y hy => ?_).trans ?_)
  · exact Finsupp.single_eq_of_ne' hy
  · exact Finsupp.single_eq_same

/-- The image of a chain as a sum over the fibres of a map. -/
private theorem mapDomain_eq_finsum [Finite X] (p : X → C) (n : X → ZMod 2) :
    (Finsupp.equivFunOnFinite.symm n).mapDomain p =
      ∑ᶠ y, Finsupp.single y (∑ᶠ t ∈ p ⁻¹' {y}, n t) := by
  classical
  have := Fintype.ofFinite X
  have h1 (y : C) : ∑ᶠ t ∈ p ⁻¹' {y}, n t = ∑ t with p t = y, n t := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (toFinite _)]
    congr 1
    ext
    simp
  have h2 : (Function.support fun y => ∑ᶠ t ∈ p ⁻¹' {y}, n t).Finite := by
    refine (finite_range p).subset fun y hy => ?_
    by_contra h
    exact hy (finsum_mem_eq_zero_of_forall_eq_zero fun t ht => (h ⟨t, ht⟩).elim)
  ext y
  rw [finsum_single_apply h2, h1]
  simp [Finsupp.mapDomain, Finsupp.sum_fintype, Finsupp.single_apply, Finset.sum_ite]

/-- Two maps onto sets with the same fibres. -/
private theorem card_eq_of_surjective {α β γ : Type*} {f : α → β} {g : α → γ} (hf : f.Surjective)
    (hg : g.Surjective) (h : ∀ x y, f x = f y ↔ g x = g y) : Nat.card β = Nat.card γ := by
  refine Nat.card_congr (.ofBijective (g ∘ Function.surjInv hf) ⟨fun x y e => ?_, fun z => ?_⟩)
  · rw [← Function.surjInv_eq hf x, ← Function.surjInv_eq hf y]
    exact (h _ _).2 e
  · obtain ⟨x, rfl⟩ := hg z
    exact ⟨f x, (h _ _).1 (Function.surjInv_eq hf _)⟩

/-- The image of a map which depends on finitely many values only. -/
private theorem finite_of_surjective {α β γ : Type*} {f : α → β} {g : α → γ} (hf : f.Surjective)
    (hg : (range g).Finite) (h : ∀ x y, g x = g y → f x = f y) : Finite β := by
  have := hg.to_subtype
  refine .of_surjective (fun z : range g => f z.2.choose) fun y => ?_
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨⟨g x, x, rfl⟩, h _ _ (Exists.choose_spec (⟨x, rfl⟩ : g x ∈ range g))⟩

/-- Paths with the same translates. -/
private theorem range_translate_eq_iff {u v : ℝ → X} :
    (range fun (s : ℝ) r => u (r + s)) = (range fun (s : ℝ) r => v (r + s)) ↔
      ∃ s : ℝ, v = fun r => u (r + s) := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ : v ∈ range fun (s : ℝ) r => u (r + s) := h ▸ ⟨0, by simp⟩
    exact ⟨s, hs.symm⟩
  · rintro ⟨s, rfl⟩
    refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨r, rfl⟩
    · exact ⟨r - s, funext fun x => congrArg u (by ring)⟩
    · exact ⟨r + s, funext fun x => congrArg u (by ring)⟩

/-- The generators `X` modulo the group `Γ` are a part of the generators `C`, and on this part the
differential `d` counts with the matrix `D`. -/
structure IsQuotient [Finite X] (d : (C →₀ ZMod 2) →ₗ[ZMod 2] C →₀ ZMod 2)
    (D : Matrix X X (ZMod 2)) (p : X → C) (Γ : Subgroup (Equiv.Perm X)) : Prop where
  mul_self {γ} : γ ∈ Γ → γ * γ = 1
  eq_one {γ s} : γ ∈ Γ → γ s = s → γ = 1
  apply_eq_iff {s t} : p s = p t ↔ ∃ γ ∈ Γ, γ s = t
  apply_apply {γ s t} : γ ∈ Γ → D (γ s) (γ t) = D s t
  differential_eq (s : X) : d (.single (p s) 1) =
    (Finsupp.equivFunOnFinite.symm (D s)).mapDomain p
  differential_apply {c} : c ∉ range p → ∀ s, d (.single c 1) (p s) = 0

end Sums

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M] {K U w : Set M}

local instance : BorelSpace M := ⟨rfl⟩

variable {a : FloerData (𝓡 3) K U w} {hA : ∀ i, Convex ℝ (a.atlas.domain i)}
  {c : MarkedConnection a.atlas U w}

/-- The connection on the marked bundle of a function. -/
private theorem isConnection_form {x : Bifold a.atlas → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hx : (markedSlice a.metric a.isOriented hA c).quaternions.IsConnection x) :
    c.bundle.IsConnection (c.form + ofForm a.metric hA c.bundle x) ∧
      toForm a.metric hA (c.form + ofForm a.metric hA c.bundle x - c.form) = x :=
  ⟨isConnection_add_ofForm a.metric a.isOriented hA c.isConnection hx,
    toForm_add_ofForm_sub a.metric a.isOriented hA c.isConnection hx⟩

omit [IsManifold (𝓡 3) ∞ M] [Nonempty M] in
/-- The function of a connection on the marked bundle. -/
private theorem add_ofForm_toForm {α : FrameOneForm a.atlas} (hα : c.bundle.IsConnection α) :
    c.form + ofForm a.metric hA c.bundle (toForm a.metric hA (α - c.form)) = α := by
  rw [ofForm_toForm a.metric hA (isOneForm_sub hα c.isConnection), add_sub_cancel]

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M] in
/-- An isomorphism which is the identity on the charts carries connections to themselves only. -/
private theorem eq_of_carries {P Q : BifoldBundle a.atlas} {τ : FrameZeroForm a.atlas}
    {α β : FrameOneForm a.atlas} (h1 : ∀ i, ∀ x ∈ a.atlas.domain i, τ i x = 1)
    (hα : P.IsConnection α) (hβ : Q.IsConnection β) (h : Carries τ α β) : β = α := by
  funext i x
  by_cases hx : x ∈ a.atlas.domain i
  · funext μ
    have h2 : τ i =ᶠ[nhds x] fun _ => 1 :=
      Filter.eventually_of_mem ((a.atlas.isOpen_domain i).mem_nhds hx) (h1 i)
    simpa [h1 i x hx, pderiv, h2.fderiv_eq] using h i x hx μ
  · rw [hα.2.1 i x hx, hβ.2.1 i x hx]

variable {S : SliceTerm (markedSlice a.metric a.isOriented hA c).quaternions}
  (hS : IsTermOf a.metric a.isOriented hA a.perturbation c.spin c.isConnection S) (hf : IsFree a)
  (hN : ((markedSlice a.metric a.isOriented hA c).datum S).IsRegularModTwo)

section Paths

variable {b d : {b // S.IsCritical b}} {t t' : S.CriticalClass}
  {u v : ℝ → Bifold a.atlas → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {B : ℝ → FrameOneForm a.atlas}
  {c' : MarkedConnection a.atlas U w} {τ : FrameZeroForm a.atlas}

include hS

/-- **Critical connections of isomorphic bundles.** -/
theorem exists_carries (hτ : c'.bundle.IsBundleIso c.bundle τ)
    (hc : c'.spin.IsCompatible c.spin (U \ (K ∪ w)) τ) {α : FrameOneForm a.atlas}
    (hα : α ∈ criticalForms a.metric a.perturbation c'.spin) :
    ∃ b : {b // S.IsCritical b}, Carries τ α (c.form + ofForm a.metric hA c.bundle b.1) ∧
      toClass hS ⟦b⟧ = Quot.mk _ ⟨⟨c'.bundle, α, hα.1, c'.spin, c'.isMarking⟩, hα⟩ := by
  have h1 := (keeps_of_isCompatible (π := a.perturbation) hτ hc).mem_criticalSet hτ
    (isConnection_carriedForm hτ hα.1) (carries_carriedForm hτ) hα
  have h2 : Carries τ α (c.form + ofForm a.metric hA c.bundle
      (toForm a.metric hA (carriedForm τ α - c.form))) :=
    (add_ofForm_toForm h1.1).symm ▸ carries_carriedForm hτ
  refine ⟨⟨_, (isCritical_toForm_iff a.metric a.isOriented hA c.isConnection hS h1.1).2 h1⟩, h2, ?_⟩
  rw [toClass_mk]
  exact ((criticalClass_eq_iff a _ _).2 ⟨τ, hτ, h2, hc⟩).symm

include hN

/-- The trajectories of index one over the orbifold are official ones. -/
private theorem exists_isFlowLine
    (hu : u ∈ ((markedSlice a.metric a.isOriented hA c).datum S).rigidTrajectories b t) :
    ∃ d : {b // S.IsCritical b}, (⟦d⟧ : S.CriticalClass) = t ∧ S.IsTrajectory b.1 d.1 u ∧
      IsFlowLine a.metric a.perturbation c.spin (c.form + ofForm a.metric hA c.bundle b.1)
        (c.form + ofForm a.metric hA c.bundle d.1)
        (fun r => c.form + ofForm a.metric hA c.bundle (u r)) ∧
      HasIndex a.metric a.perturbation c.spin
        (fun r => c.form + ofForm a.metric hA c.bundle (u r)) 1 := by
  obtain ⟨h1, d, hd, h2⟩ := hu
  exact ⟨d, hd, h2, isFlowLine_of_isTrajectory a.metric a.isOriented hA c.isConnection hS h2,
    h1 ▸ hasIndex_of_isTrajectory hS hN.isRegular h2⟩

/-- **Official trajectories of index one** on isomorphic bundles are trajectories over the
orbifold. -/
private theorem mem_rigidTrajectories (hτ : c'.bundle.IsBundleIso c.bundle τ)
    (hc : c'.spin.IsCompatible c.spin (U \ (K ∪ w)) τ) {α β : FrameOneForm a.atlas}
    (hα : c'.bundle.IsConnection α) (hβ : c'.bundle.IsConnection β)
    (h : IsFlowLine a.metric a.perturbation c'.spin α β B)
    (h1 : HasIndex a.metric a.perturbation c'.spin B 1)
    (hb : Carries τ α (c.form + ofForm a.metric hA c.bundle b.1))
    (hd : Carries τ β (c.form + ofForm a.metric hA c.bundle d.1)) (ht : ⟦d⟧ = t) :
    (fun r => toForm a.metric hA (carriedForm τ (B r) - c.form)) ∈
      ((markedSlice a.metric a.isOriented hA c).datum S).rigidTrajectories b t := by
  obtain ⟨h2, h3⟩ := isConnection_form b.2.1
  obtain ⟨h4, h5⟩ := isConnection_form d.2.1
  obtain ⟨h6, h7⟩ := (keeps_of_isCompatible (π := a.perturbation) hτ hc).isFlowLine (g := a.metric)
    hτ hα hβ h
  rw [← eq_carriedForm_of_carries hτ.2.1 h2.2.1 hb,
    ← eq_carriedForm_of_carries hτ.2.1 h4.2.1 hd] at h6
  have h8 := isTrajectory_of_isFlowLine a.metric a.isOriented hA c.isConnection hS h2 h4 h6
  rw [h3, h5] at h8
  have h9 := hasIndex_of_isTrajectory hS hN.isRegular h8
  simp only [add_ofForm_toForm (h6.1 _)] at h9
  exact ⟨hasIndex_unique_of_isConnection _ _ _ h6.1 h9 (h7 1 h1), d, ht, h8⟩

include hf

/-- **Isomorphic trajectories** which start at one critical connection are equal. -/
private theorem eq_of_carries_path
    (hu : u ∈ ((markedSlice a.metric a.isOriented hA c).datum S).rigidTrajectories b t)
    (hv : v ∈ ((markedSlice a.metric a.isOriented hA c).datum S).rigidTrajectories b t')
    (hτ : c.bundle.IsBundleIso c.bundle τ)
    (hc : c.spin.IsCompatible c.spin (U \ (K ∪ w)) τ) {s : ℝ}
    (h : ∀ r, Carries τ (c.form + ofForm a.metric hA c.bundle (u (r + s)))
      (c.form + ofForm a.metric hA c.bundle (v r))) : v = fun r => u (r + s) := by
  obtain ⟨d, -, h1, -⟩ := exists_isFlowLine hS hN hu
  obtain ⟨d', -, h2, -⟩ := exists_isFlowLine hS hN hv
  have h3 (r : ℝ) := isConnection_form (h1.isFlowLine.isConnectionPath.isConnection r)
  have h4 (r : ℝ) := isConnection_form (h2.isFlowLine.isConnectionPath.isConnection r)
  have hb := (isConnection_form b.2.1).1
  have hd := (isConnection_form d.2.1).1
  -- the isomorphism keeps the start
  have h5 := ((keeps_of_isCompatible (π := a.perturbation) hτ hc).isFlowLine (g := a.metric) hτ
    hb hd (isFlowLine_of_isTrajectory a.metric a.isOriented hA c.isConnection hS
      (h1.comp_add s))).1
  have h6 := isTrajectory_of_isFlowLine a.metric a.isOriented hA c.isConnection hS
    (isConnection_carriedForm hτ hb) (isConnection_carriedForm hτ hd) h5
  simp only [← eq_carriedForm_of_carries hτ.2.1 (h4 _).1.2.1 (h _), (h4 _).2] at h6
  have h7 : toForm a.metric hA (carriedForm τ (c.form + ofForm a.metric hA c.bundle b.1) -
      c.form) = b.1 := funext fun p => tendsto_nhds_unique (h6.tendsto_atBot p) (h2.tendsto_atBot p)
  have h8 := carries_carriedForm (B := c.form + ofForm a.metric hA c.bundle b.1) hτ
  rw [← add_ofForm_toForm (hA := hA) (isConnection_carriedForm hτ hb), h7] at h8
  funext r
  rw [← (h4 r).2, eq_of_carries (hf (ofCritical hS b) τ ⟨hτ, h8, hc⟩) (h3 (r + s)).1 (h4 r).1 (h r),
    (h3 _).2]

end Paths

/-- The trajectories of index one which start at `b` and end in the official class `y`. -/
private def paths (b : {b // S.IsCritical b}) (y : a.CriticalClass) :
    Set (ℝ → Bifold a.atlas → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :=
  {u | ∃ t ∈ toClass hS ⁻¹' {y},
    u ∈ ((markedSlice a.metric a.isOriented hA c).datum S).rigidTrajectories b t}

/-- They are official trajectories. -/
private def toTrajectory {b : {b // S.IsCritical b}} {y : a.CriticalClass} (u : paths hS b y) :
    a.Trajectory (Quot.mk _ (ofCritical hS b)) y :=
  ⟨((ofCritical hS b).1, fun r => c.form + ofForm a.metric hA c.bundle (u.1 r)), by
    obtain ⟨u, t, rfl, hu⟩ := u
    obtain ⟨d, rfl, -, h1, h2⟩ := exists_isFlowLine hS hN hu
    exact ⟨(ofCritical hS b).2, _, (ofCritical hS d).2, h1, h2, rfl, (toClass_mk hS d).symm⟩⟩

/-- All official trajectories are isomorphic to such. -/
private theorem exists_mk_toTrajectory_eq {b : {b // S.IsCritical b}} {y : a.CriticalClass}
    (q : a.UnparametrisedTrajectory (Quot.mk _ (ofCritical hS b)) y) :
    ∃ u : paths hS b y, Quot.mk _ (toTrajectory hS hN u) = q := by
  obtain ⟨⟨⟨c', B⟩, hx, β, hy, h1, h2, h3, rfl⟩, rfl⟩ := Quot.exists_rep q
  obtain ⟨τ, hτ, h4, hc⟩ := (criticalClass_eq_iff a _ _).1 h3
  obtain ⟨d, hd, h5⟩ := exists_carries hS hτ hc hy
  refine ⟨⟨_, ⟦d⟧, h5, mem_rigidTrajectories hS hN hτ hc hx.1 hy.1 h1 h2 h4 hd rfl⟩,
    (Quot.sound ⟨τ, 0, hτ, hc, fun r => ?_⟩).symm⟩
  have h6 : c.bundle.IsConnection (carriedForm τ (B r)) := isConnection_carriedForm hτ (h1.1 r)
  have h7 : Carries τ (B r) (c.form + ofForm a.metric hA c.bundle
      (toForm a.metric hA (carriedForm τ (B r) - c.form))) :=
    (add_ofForm_toForm h6).symm ▸ carries_carriedForm hτ
  show Carries τ (B (r + 0)) _
  rw [add_zero]
  exact h7

/-- Translates are isomorphic. -/
private theorem mk_toTrajectory_eq {b : {b // S.IsCritical b}} {y : a.CriticalClass}
    {u v : paths hS b y} {s : ℝ} (h : v.1 = fun r => u.1 (r + s)) :
    (Quot.mk _ (toTrajectory hS hN u) : a.UnparametrisedTrajectory _ y) =
      Quot.mk _ (toTrajectory hS hN v) := by
  refine Quot.sound ⟨_, s, (isIso_refl c).1, (isIso_refl c).2.2, fun r => ?_⟩
  have h1 := (isIso_refl (trajectorySlice a (toTrajectory hS hN v) r)).2.1
  show Carries _ (c.form + ofForm a.metric hA c.bundle (u.1 (r + s))) _
  rw [← congrFun h r]
  exact h1

include hN

/-- **Finitely many trajectories** of index one start at a generator. -/
theorem finite_unparametrisedTrajectory (b : {b // S.IsCritical b}) :
    Finite (Σ y, a.UnparametrisedTrajectory (Quot.mk _ (ofCritical hS b)) y) := by
  have : Finite S.CriticalClass := inferInstanceAs (Finite hN.slice.Generator)
  refine finite_of_surjective (α := Σ y, paths hS b y)
    (f := fun u => ⟨u.1, Quot.mk _ (toTrajectory hS hN u.2)⟩)
    (g := fun u => (u.1, range fun (s : ℝ) r => u.2.1 (r + s))) (fun ⟨y, q⟩ => ?_)
    (((finite_range (toClass hS)).prod (finite_iUnion fun t : S.CriticalClass =>
      (hN.finite_orbits b t).1)).subset ?_) fun u v h => ?_
  · obtain ⟨u, rfl⟩ := exists_mk_toTrajectory_eq hS hN q
    exact ⟨⟨y, u⟩, rfl⟩
  · rintro _ ⟨⟨_, u, t, rfl, hu⟩, rfl⟩
    exact ⟨mem_range_self t, mem_iUnion_of_mem t ⟨u, hu, rfl⟩⟩
  · obtain ⟨y, u, hu⟩ := u
    obtain ⟨y', v, hv⟩ := v
    obtain rfl : y = y' := congrArg Prod.fst h
    obtain ⟨s, hs⟩ := range_translate_eq_iff.1 (congrArg Prod.snd h)
    exact congrArg (Sigma.mk y) (mk_toTrajectory_eq hS hN hs)

include hS

/-- The numbers of trajectories do not decrease under automorphisms of the marked bundle. -/
private theorem ncard_orbits_le {τ : FrameZeroForm a.atlas} (hτ : c.bundle.IsBundleIso c.bundle τ)
    (hc : c.spin.IsCompatible c.spin (U \ (K ∪ w)) τ) {e : S.CriticalClass → S.CriticalClass}
    (he : ∀ b d : {b // S.IsCritical b}, Carries τ (c.form + ofForm a.metric hA c.bundle b.1)
      (c.form + ofForm a.metric hA c.bundle d.1) → e ⟦b⟧ = ⟦d⟧) (s t : S.CriticalClass) :
    (((markedSlice a.metric a.isOriented hA c).datum S).orbits s.out t).ncard ≤
      (((markedSlice a.metric a.isOriented hA c).datum S).orbits (e s).out (e t)).ncard := by
  let F (u : ℝ → Bifold a.atlas → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (r : ℝ) :=
    toForm a.metric hA (carriedForm τ (c.form + ofForm a.metric hA c.bundle (u r)) - c.form)
  have hF (u : ℝ → Bifold a.atlas → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
      F '' (range fun (s : ℝ) r => u (r + s)) = range fun (s : ℝ) r => F u (r + s) :=
    (range_comp F _).symm
  obtain ⟨b, hb, -⟩ := exists_carries (c' := c) hS hτ hc (ofCritical hS s.out).2
  have h1 : (⟦(e s).out⟧ : S.CriticalClass) = ⟦b⟧ :=
    (e s).out_eq.trans ((congrArg e s.out_eq.symm).trans (he _ _ hb))
  refine le_of_le_of_eq (ncard_le_ncard_of_injOn (image F) ?_ ?_ (hN.finite_orbits b (e t)).1)
    ((hN.finite_orbits b (e t)).2 _ h1).symm
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨d, rfl, -, h2, h3⟩ := exists_isFlowLine hS hN hu
    obtain ⟨d', hd, -⟩ := exists_carries (c' := c) hS hτ hc (ofCritical hS d).2
    exact ⟨F u, mem_rigidTrajectories (c' := c) hS hN hτ hc (ofCritical hS s.out).2.1
      (ofCritical hS d).2.1 h2 h3 hb hd (he d d' hd).symm, (hF u).symm⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
    obtain ⟨r, hr⟩ := range_translate_eq_iff.1 ((hF u).symm.trans (h.trans (hF v)))
    refine range_translate_eq_iff.2 ⟨r, funext fun x => ?_⟩
    obtain ⟨-, _, -, hu⟩ := hu
    obtain ⟨-, _, -, hv⟩ := hv
    have h2 := isConnection_form (hu.isFlowLine.isConnectionPath.isConnection (x + r))
    have h3 := isConnection_form (hv.isFlowLine.isConnectionPath.isConnection x)
    have h4 {α : FrameOneForm a.atlas} (hα : c.bundle.IsConnection α) :=
      eq_carriedForm_of_carries (isBundleIso_star hτ).2.1 hα.2.1
        (carries_symm hτ.1 hτ.2.1 (carries_carriedForm (B := α) hτ))
    have h5 := congrArg (fun x => c.form + ofForm a.metric hA c.bundle x) (congrFun hr x)
    simp only [F, add_ofForm_toForm (isConnection_carriedForm hτ h2.1),
      add_ofForm_toForm (isConnection_carriedForm hτ h3.1)] at h5
    rw [← h3.2, h4 h3.1, h5, ← h4 h2.1, h2.2]

include hf

/-- **The numbers of trajectories** between two generators are sums over classes. -/
theorem card_unparametrisedTrajectory (b : {b // S.IsCritical b}) (y : a.CriticalClass) :
    Nat.card (a.UnparametrisedTrajectory (Quot.mk _ (ofCritical hS b)) y) =
      ∑ᶠ t ∈ toClass hS ⁻¹' {y},
        (((markedSlice a.metric a.isOriented hA c).datum S).orbits b t).ncard := by
  have : Finite S.CriticalClass := inferInstanceAs (Finite hN.slice.Generator)
  refine Eq.trans ?_ ((toFinite (toClass hS ⁻¹' {y})).ncard_biUnion
    (fun t _ => (hN.finite_orbits b t).1) ?_)
  · rw [← Nat.card_coe_set_eq]
    refine card_eq_of_surjective (f := fun u => Quot.mk _ (toTrajectory hS hN u))
      (g := fun u : paths hS b y => ⟨range fun (s : ℝ) r => u.1 (r + s), ?_⟩)
        (exists_mk_toTrajectory_eq hS hN) (fun q => ?_) fun u v => ?_
    · obtain ⟨u, t, ht, hu⟩ := u
      exact mem_biUnion ht ⟨u, hu, rfl⟩
    · obtain ⟨O, hO⟩ := q
      obtain ⟨t, ht, u, hu, rfl⟩ := mem_iUnion₂.1 hO
      exact ⟨⟨u, t, ht, hu⟩, rfl⟩
    · refine (unparametrisedTrajectory_eq_iff a _ _).trans (Iff.trans ?_
        (Subtype.ext_iff.trans range_translate_eq_iff).symm)
      obtain ⟨u, t, ht, hu⟩ := u
      obtain ⟨v, t', ht', hv⟩ := v
      constructor
      · rintro ⟨τ, s, h1⟩
        exact ⟨s, eq_of_carries_path hS hf hN hu hv (h1 0).1 (h1 0).2.2 fun r => (h1 r).2.1⟩
      · rintro ⟨s, rfl⟩
        exact ⟨_, s, fun r => isIso_refl _⟩
  · intro t ht t' ht' htt'
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, h1⟩
    obtain ⟨s, rfl⟩ := range_translate_eq_iff.1 h1
    obtain ⟨-, d, rfl, h2⟩ := hu
    obtain ⟨-, d', rfl, h3⟩ := hv
    exact htt' (congrArg _ (Subtype.ext (funext fun p =>
      tendsto_nhds_unique (h2.tendsto_atTop p) ((h3.comp_add s).tendsto_atTop p))))

/-- **The official complex of one bundle** is the quotient of a complex over the orbifold by a group
which comes from automorphisms of the marked bundle. -/
theorem exists_isQuotient_of_isBundleIso :
    ∃ Γ, IsQuotient (X := hN.slice.Generator) a.differential hN.slice.differential (toClass hS) Γ ∧
      ∀ γ ∈ Γ, ∃ τ ∈ {τ | c.bundle.IsBundleIso c.bundle τ ∧
          c.spin.IsCompatible c.spin (U \ (K ∪ w)) τ}, ∀ b d : {b // S.IsCritical b},
        Carries τ (c.form + ofForm a.metric hA c.bundle b.1)
          (c.form + ofForm a.metric hA c.bundle d.1) → γ ⟦b⟧ = ⟦d⟧ := by
  have : Finite S.CriticalClass := inferInstanceAs (Finite hN.slice.Generator)
  obtain ⟨Γ, h1, h2, h3, h4⟩ := (hf.isSymmetryGroup (c := c)).exists_subgroup hS
  have h5 (x : a.CriticalClass) : a.differential (.single x 1) =
      ∑ᶠ y, .single y ((Nat.card (a.UnparametrisedTrajectory x y) : ℕ) : ZMod 2) := by
    simp [FloerData.differential, Finsupp.linearCombination_single]
  have h6 (b d : {b // S.IsCritical b}) :
      toClass hS ⟦b⟧ = toClass hS ⟦d⟧ ↔ ∃ γ ∈ Γ, γ ⟦b⟧ = ⟦d⟧ := by
    rw [toClass_mk, toClass_mk, h4]
    exact (criticalClass_eq_iff a _ _).trans (exists_congr fun τ =>
      ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩)
  have h7 : IsQuotient (X := S.CriticalClass) a.differential (fun s t =>
      ((((markedSlice a.metric a.isOriented hA c).datum S).orbits s.out t).ncard : ZMod 2))
        (toClass hS) Γ := by
    refine ⟨fun h => h1 _ h, fun h => h2 _ h _, fun {s t} => Quotient.inductionOn₂ s t h6,
      fun {γ s t} h => ?_, fun s => ?_, fun {x} hx s => ?_⟩
    · obtain ⟨τ, ⟨hτ, hc⟩, h7⟩ := h3 γ h
      have h8 (s : S.CriticalClass) : γ (γ s) = s := congrArg (fun e => e s) (h1 γ h)
      have h9 := ncard_orbits_le hS hN hτ hc h7
      refine congrArg Nat.cast (le_antisymm ?_ (h9 s t))
      have h10 := h9 (γ s) (γ t)
      rwa [h8, h8] at h10
    · rw [h5, mapDomain_eq_finsum]
      exact finsum_congr fun y => congrArg (Finsupp.single y)
        ((congrArg Nat.cast (card_unparametrisedTrajectory hS hf hN s.out y)).trans
          (Nat.cast_finsum_mem (toFinite _) _))
    · have h7 : IsEmpty (a.UnparametrisedTrajectory x (toClass hS s)) := by
        refine ⟨fun q => ?_⟩
        obtain ⟨⟨⟨c', B⟩, hx', β, hy, -, -, rfl, h7⟩, -⟩ := Quot.exists_rep q
        obtain ⟨τ, hτ, -, hc⟩ := (criticalClass_eq_iff a _ _).1 h7
        obtain ⟨b, -, hb⟩ := exists_carries (c' := c') hS hτ hc hx'
        exact hx ⟨⟦b⟧, hb⟩
      rw [h5]
      by_cases h8 : (Function.support fun y =>
          ((Nat.card (a.UnparametrisedTrajectory x y) : ℕ) : ZMod 2)).Finite
      · rw [finsum_single_apply h8, Nat.card_of_isEmpty, Nat.cast_zero]
      · rw [finsum_of_infinite_support, Finsupp.zero_apply]
        exact fun h9 => h8 (h9.subset fun y hy h0 => hy (Finsupp.single_eq_zero.1 h0))
  exact ⟨Γ, h7, h3⟩

/-- **The official complex of one bundle** is the quotient of a complex over the orbifold. -/
theorem exists_isQuotient :
    ∃ Γ, IsQuotient (X := hN.slice.Generator) a.differential hN.slice.differential
      (toClass hS) Γ :=
  (exists_isQuotient_of_isBundleIso hS hf hN).imp fun _ h => h.1

end FurtherProofs.Orbifold.Official
