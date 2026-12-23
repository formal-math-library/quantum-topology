/-
Signs of loops from signs which compare near points.
-/
import Canon.TopologicalTheories.Excision.SignClass
import Canon.Lemmas.FurtherProofs.Excision.PathSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.UnitSigns

/-!
# Signs of loops

Signs which compare each point with the points near it, and which multiply there, have a product
along each path.  They are the changes of a function over an open set if their products along all
loops in the set are `1`.  So these products can be read off from the open sets over which the signs
are changes of a function, and the same holds for a class in the first cohomology with coefficients
in `ZMod 2`.

## Main definitions

* `FarTopology.Excision.IsLocalSign`: signs which compare near points.
* `FarTopology.Excision.pathSign`: their product along a path.

## Main results

* `FarTopology.Excision.IsLocalSign.exists_iff`: **signs which are changes of a function**.
* `FarTopology.Excision.IsLocalSign.pathSign_eq_of_homotopy`: signs of homotopic loops.
* `FarTopology.Excision.IsLocalSign.pathSign_eq_one_iff`: **signs of loops and classes**.
-/

open Set Filter Topology
open FurtherProofs.Orbifold (exists_signs_of_simplyConnected)

namespace FarTopology.Excision

variable {X : Type*} [TopologicalSpace X] {R N : Set X} {σ σ' : X → X → ℤˣ}

/-- Signs which compare each point of `R` with the points near it, and which multiply there. -/
def IsLocalSign (σ : X → X → ℤˣ) (R : Set X) : Prop :=
  ∀ m ∈ R, ∀ᶠ m' in 𝓝 m, ∀ᶠ z in 𝓝 m', σ m z = σ m m' * σ m' z

/-- A point has the sign `1` compared with itself. -/
theorem IsLocalSign.self (hσ : IsLocalSign σ R) {m : X} (hm : m ∈ R) : σ m m = 1 :=
  mul_eq_right.1 (hσ m hm).self_of_nhds.self_of_nhds.symm

/-- **Products** of signs of points. -/
theorem IsLocalSign.mul (hσ : IsLocalSign σ R) (hσ' : IsLocalSign σ' R) :
    IsLocalSign (fun m z => σ m z * σ' m z) R := fun m hm => by
  filter_upwards [hσ m hm, hσ' m hm] with m' h1 h2
  filter_upwards [h1, h2] with z h3 h4
  rw [h3, h4, mul_mul_mul_comm]

/-- Signs of points may be pulled back. -/
theorem IsLocalSign.comp {Y : Type*} [TopologicalSpace Y] {S : Set Y} (hσ : IsLocalSign σ R)
    {f : Y → X} (hf : Continuous f) (hS : MapsTo f S R) :
    IsLocalSign (fun y z => σ (f y) (f z)) S := fun y hy => by
  filter_upwards [hf.continuousAt.eventually (hσ _ (hS hy))] with z hz
  exact hf.continuousAt.eventually hz

variable {C : Type*} [TopologicalSpace C]

/-- The signs `ε` along the map `f` change as `σ` says. -/
private def IsTransport (σ : X → X → ℤˣ) (f : C → X) (ε : C → ℤˣ) : Prop :=
  ∀ t, ∀ᶠ u in 𝓝 t, ε u = ε t * σ (f t) (f u)

/-- **Signs along maps** from simply connected spaces. -/
private theorem IsLocalSign.exists_isTransport [SimplyConnectedSpace C]
    [LocallyPathConnectedSpace C] (hσ : IsLocalSign σ R) {f : C → X} (hf : Continuous f)
    (hR : ∀ t, f t ∈ R) : ∃ ε, IsTransport σ f ε := by
  let A (t : C) : Set C :=
    interior {u | ∀ᶠ v in 𝓝 u, σ (f t) (f v) = σ (f t) (f u) * σ (f u) (f v)}
  have hA (t : C) : t ∈ A t := by
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [hf.continuousAt.eventually (hσ _ (hR t))] with u hu
    exact hf.continuousAt.eventually hu
  have hA' {t u : C} (h : u ∈ A t) :
      ∀ᶠ v in 𝓝 u, σ (f t) (f v) = σ (f t) (f u) * σ (f u) (f v) := by
    have h1 := interior_subset h
    exact h1
  obtain ⟨ε, hε, hεc, hεe⟩ := exists_signs_of_simplyConnected (A := A) (fun _ => isOpen_interior)
    (fun t => ⟨t, hA t⟩) (f := fun t u => ((σ (f t) (f u) : ℤ) : ℝ)) fun i j x hx => by
      refine ⟨by simp, ?_⟩
      have h1 : ∀ a b c d e : ℤˣ, a = b * c → d = e * c → a * d = b * e := by decide
      have h2 : ∀ a b c d : ℤˣ, a * b = c * d → c = d → a = b := by decide
      have h3 : ∀ a b c d : ℤˣ, a * b = c * d → c = -d → a = -b := by decide
      have h4 : ∀ᶠ y in 𝓝 x, σ (f j) (f y) * σ (f i) (f y) = σ (f j) (f x) * σ (f i) (f x) := by
        filter_upwards [hA' hx.1, hA' hx.2] with y h5 h6
        exact h1 _ _ _ _ _ h6 h5
      have h7 : ∀ a b : ℤˣ, a = b ∨ a = -b := by decide
      refine (h7 (σ (f j) (f x)) (σ (f i) (f x))).imp (fun h => h4.mono fun y hy => ?_)
        fun h => h4.mono fun y hy => ?_
      · rw [h2 _ _ _ _ hy h]
      · rw [h3 _ _ _ _ hy h]
        simp
  have h1 (t) : ∃ e : ℤˣ, ((e : ℤ) : ℝ) = ε t t := (hε t t).elim (fun h => ⟨1, by simp [h]⟩)
    fun h => ⟨-1, by simp [h]⟩
  choose e he using h1
  refine ⟨e, fun t => ?_⟩
  filter_upwards [isOpen_interior.mem_nhds (hA t), hεc t t (hA t)] with u hu hu'
  have h2 := hεe t u u ⟨hu, hA u⟩
  simp only [hσ.self (hR u), hu', smul_eq_mul, ← he] at h2
  have h3 : ((e t * σ (f t) (f u) : ℤˣ) : ℤ) = e u := by
    simpa using (by exact_mod_cast h2 : ((e t : ℤ) * (σ (f t) (f u) : ℤ)) = e u * ((1 : ℤˣ) : ℤ))
  exact Units.ext h3.symm

omit [TopologicalSpace X] in
/-- Two transports along a map differ by a constant sign. -/
private theorem IsTransport.mul_eq [PreconnectedSpace C] {f : C → X} {ε ε' : C → ℤˣ}
    (h : IsTransport σ f ε) (h' : IsTransport σ f ε') (t u : C) : ε t * ε u = ε' t * ε' u := by
  have h1 : IsLocallyConstant fun t => ε t * ε' t :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
      filter_upwards [h t, h' t] with u h1 h2
      rw [h1, h2, mul_mul_mul_comm, Int.units_mul_self, mul_one]
  have h2 := h1.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ t) (mem_univ u)
  have h3 : ∀ a b c d : ℤˣ, a * b = c * d → a * c = b * d := by decide
  exact h3 _ _ _ _ h2

omit [TopologicalSpace X] in
/-- Transports may be pulled back. -/
private theorem IsTransport.comp {C' : Type*} [TopologicalSpace C'] {f : C → X} {ε : C → ℤˣ}
    (h : IsTransport σ f ε) {g : C' → C} (hg : Continuous g) :
    IsTransport σ (fun t => f (g t)) fun t => ε (g t) :=
  fun t => hg.continuousAt.eventually (h (g t))

variable {x y : X} {γ : Path x y} {ε : unitInterval → ℤˣ}

private theorem IsLocalSign.exists_isTransport_path (hσ : IsLocalSign σ R) (hγ : range γ ⊆ R) :
    ∃ ε, IsTransport σ γ ε := by
  obtain ⟨ε, hε⟩ := hσ.exists_isTransport γ.continuous_extend fun t =>
    hγ (γ.extend_range ▸ mem_range_self t)
  have h1 := hε.comp (g := fun t : unitInterval => (t : ℝ)) continuous_subtype_val
  simp only [γ.extend_extends'] at h1
  exact ⟨_, h1⟩

open Classical in
/-- **The product of signs along a path.** -/
noncomputable def pathSign (σ : X → X → ℤˣ) ⦃x y : X⦄ (γ : Path x y) : ℤˣ :=
  if h : ∃ ε, IsTransport σ γ ε then h.choose 0 * h.choose 1 else 1

private theorem IsTransport.pathSign_eq (h : IsTransport σ γ ε) : pathSign σ γ = ε 0 * ε 1 := by
  have h1 : ∃ ε, IsTransport σ γ ε := ⟨ε, h⟩
  rw [pathSign, dif_pos h1, h1.choose_spec.mul_eq h]

/-- The product along a path of signs which are pulled back. -/
theorem pathSign_comp {Y : Type*} [TopologicalSpace Y] {f : Y → X} {y z : Y} {δ : Path y z}
    {γ : Path (f y) (f z)} (h : ∀ t, γ t = f (δ t)) :
    pathSign (fun y z => σ (f y) (f z)) δ = pathSign σ γ := by
  classical
  have h1 : IsTransport (fun y z => σ (f y) (f z)) δ = IsTransport σ γ := by
    funext ε
    simp only [IsTransport, h]
  exact congrArg (fun p : (unitInterval → ℤˣ) → Prop =>
    if h : ∃ ε, p ε then h.choose 0 * h.choose 1 else 1) h1

/-- The product along a path of a product of signs. -/
theorem IsLocalSign.pathSign_mul (hσ : IsLocalSign σ R) (hσ' : IsLocalSign σ' R)
    (hγ : range γ ⊆ R) : pathSign (fun m z => σ m z * σ' m z) γ = pathSign σ γ * pathSign σ' γ := by
  obtain ⟨ε, hε⟩ := hσ.exists_isTransport_path hγ
  obtain ⟨ε', hε'⟩ := hσ'.exists_isTransport_path hγ
  have h1 : IsTransport (fun m z => σ m z * σ' m z) γ fun t => ε t * ε' t := fun t => by
    filter_upwards [hε t, hε' t] with u h1 h2
    rw [h1, h2, mul_mul_mul_comm]
  rw [h1.pathSign_eq, hε.pathSign_eq, hε'.pathSign_eq, mul_mul_mul_comm]

/-- Products along paths multiply. -/
theorem IsLocalSign.isMultiplicative (hσ : IsLocalSign σ R) : IsMultiplicative (pathSign σ) R :=
  fun x y γ hγ a b c => by
    obtain ⟨ε, hε⟩ := hσ.exists_isTransport_path hγ
    have h1 (a b) : pathSign σ (γ.subpath a b) = ε a * ε b := by
      have h2 : IsTransport σ (γ.subpath a b) fun t => ε (Icc.convexComb a b t) :=
        hε.comp (.subtype_mk (by fun_prop) _)
      rw [h2.pathSign_eq]
      simp
    have h2 : ∀ a b c : ℤˣ, a * b * (b * c) = a * c := by decide
    rw [h1, h1, h1, h2]

/-- **Homotopic loops** have the same product. -/
theorem IsLocalSign.pathSign_eq_of_homotopy (hσ : IsLocalSign σ R)
    {f : unitInterval × unitInterval → X} (hf : Continuous f) (hR : ∀ p, f p ∈ R)
    (h : ∀ s, f (s, 0) = f (s, 1)) {γ : Path x x} (hγ : ∀ t, f (0, t) = γ t) {δ : Path y y}
    (hδ : ∀ t, f (1, t) = δ t) : pathSign σ γ = pathSign σ δ := by
  let p : ℝ → unitInterval := projIcc 0 1 zero_le_one
  obtain ⟨ε, hε⟩ := hσ.exists_isTransport (f := fun q : ℝ × ℝ => f (p q.1, p q.2))
    (by fun_prop) fun _ => hR _
  have h1 (s : unitInterval) : IsTransport σ (fun t : unitInterval => f (s, t)) fun t =>
      ε (s, t) := by
    simpa [p] using hε.comp (g := fun t : unitInterval => ((s : ℝ), (t : ℝ))) (by fun_prop)
  have h2 (t : unitInterval) : IsTransport σ (fun s : unitInterval => f (s, t)) fun s =>
      ε (s, t) := by
    simpa [p] using hε.comp (g := fun s : unitInterval => ((s : ℝ), (t : ℝ))) (by fun_prop)
  have h3 : IsTransport σ γ _ := (funext hγ : (fun t => f (0, t)) = γ) ▸ h1 0
  have h4 : IsTransport σ δ _ := (funext hδ : (fun t => f (1, t)) = δ) ▸ h1 1
  have h5 := (h2 0).mul_eq ((funext h : (fun s => f (s, 0)) = _) ▸ h2 1) 0 1
  have h6 : ∀ a b c d : ℤˣ, a * b = c * d → a * c = b * d := by decide
  rw [h3.pathSign_eq, h4.pathSign_eq]
  exact h6 _ _ _ _ h5

/-- **Signs which are changes of a function** over an open set have the product `1` along the loops
in it, and conversely. -/
theorem IsLocalSign.exists_iff [LocallyPathConnectedSpace X] (hσ : IsLocalSign σ R) (hN : IsOpen N)
    (hNR : N ⊆ R) : (∃ ε : X → ℤˣ, ∀ m ∈ N, ∀ᶠ z in 𝓝 m, ε z = ε m * σ m z) ↔
      ∀ ⦃x⦄ (γ : Path x x), range γ ⊆ N → pathSign σ γ = 1 := by
  refine ⟨fun ⟨ε, hε⟩ x γ hγ => ?_, fun h => ?_⟩
  · have h1 : IsTransport σ γ (ε ∘ γ) := fun t =>
      γ.continuous.continuousAt.eventually (hε _ (hγ (mem_range_self t)))
    rw [h1.pathSign_eq]
    simp
  · obtain ⟨e, he⟩ := hσ.isMultiplicative.exists_eq_mul hNR h
    refine ⟨e, fun m hm => ?_⟩
    obtain ⟨W, ⟨hW, hWp⟩, hWN⟩ := (path_connected_basis m).mem_iff.1
      (inter_mem (hN.mem_nhds hm) (hσ m (hNR hm)))
    filter_upwards [hW] with z hz
    obtain ⟨γ, hγ⟩ := hWp.joinedIn _ (mem_of_mem_nhds hW) z hz
    have h1 : IsTransport σ γ fun t => σ m (γ t) := fun t =>
      γ.continuous.continuousAt.eventually (hWN (hγ t)).2
    have h2 := he γ (range_subset_iff.2 fun t => (hWN (hγ t)).1)
    rw [h1.pathSign_eq, γ.source, γ.target, hσ.self (hNR hm), one_mul] at h2
    rw [h2, ← mul_assoc, Int.units_mul_self, one_mul]

private theorem symm_trans_cancel {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) : p.symm.trans (p.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- **Classes as signs of paths.** -/
private theorem exists_isMultiplicative (s : signClasses X) : ∃ F : ∀ ⦃x y : X⦄, Path x y → ℤˣ,
    IsMultiplicative F univ ∧ ∀ ⦃x⦄ (γ : Path x x), F γ = 1 ↔ s.1 x γ = 0 := by
  classical
  let e (a : ZMod 2) : ℤˣ := if a = 0 then 1 else -1
  have he : ∀ a b, e (a + b) = e a * e b := by decide
  have he' : ∀ a, e a = 1 ↔ a = 0 := by decide
  obtain ⟨hs1, hs2, hs3⟩ := s.2
  -- a base point of each path component, and signs of paths closed up there
  let r (x : X) : X := Classical.epsilon (h := ⟨x⟩) fun z => Joined x z
  have hr (x) : Joined x (r x) := Classical.epsilon_spec (p := fun z => Joined x z) ⟨x, .refl x⟩
  let G {x y : X} (b : X) (hx : Joined x b) (hy : Joined y b) (γ : Path x y) : ℤˣ :=
    e (s.1 x (γ.trans (hy.somePath.trans hx.somePath.symm)))
  have hG {x y z b : X} (hx : Joined x b) (hy : Joined y b) (hz : Joined z b) (γ : Path x y)
      (δ : Path y z) : G b hx hz (γ.trans δ) = G b hx hy γ * G b hy hz δ := by
    rw [mul_comm, ← he, ← hs3 x y γ, ← hs2]
    refine congrArg e (hs1 _ _ _ (Path.Homotopic.Quotient.eq.1 ?_))
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, symm_trans_cancel]
  have hr' {x y} (γ : Path x y) : r y = r x :=
    congrArg (fun s : Set X => Classical.epsilon (h := ⟨x⟩) (· ∈ s))
      (Set.ext fun z => ⟨Joined.trans ⟨γ⟩, Joined.trans ⟨γ.symm⟩⟩)
  let F ⦃x y : X⦄ (γ : Path x y) : ℤˣ := G (r x) (hr x) (hr' γ ▸ hr y) γ
  have h1 {x y : X} {γ δ : Path x y} (h : γ.Homotopic δ) : F γ = F δ :=
    congrArg e (hs1 _ _ _ (h.hcomp (.refl _)))
  have h2 {x y z : X} (γ : Path x y) (δ : Path y z) : F (γ.trans δ) = F γ * F δ := by
    have h3 (b : X) (hb : b = r y) (hy : Joined y b) (hz : Joined z b) : F δ = G b hy hz δ := by
      subst hb
      rfl
    rw [h3 (r x) (hr' γ).symm (hr' γ ▸ hr y) (hr' (γ.trans δ) ▸ hr z)]
    exact hG _ _ _ _ _
  refine ⟨F, fun x y γ _ a b c => ?_, fun x γ => ?_⟩
  · rw [← h2, h1 ⟨Path.Homotopy.subpathTransSubpath γ a b c⟩]
  · have h3 : s.1 x (γ.trans ((hr x).somePath.trans (hr x).somePath.symm)) = s.1 x γ :=
      hs1 _ _ _ (Path.Homotopic.Quotient.eq.1 (by simp))
    exact (he' _).trans (by rw [h3])

/-- **Signs of loops and classes.**  If signs of points are changes of a function over the same open
sets over which a class vanishes, then the class is read off from the products along loops. -/
theorem IsLocalSign.pathSign_eq_one_iff [T2Space X] [LocallyPathConnectedSpace X]
    (hσ : IsLocalSign σ R) (hR : IsOpen R) {s : signClasses X} (h : ∀ N, IsOpen N → N ⊆ R →
      ((∃ ε : X → ℤˣ, ∀ m ∈ N, ∀ᶠ z in 𝓝 m, ε z = ε m * σ m z) ↔ VanishesOn s N))
    {γ : Path x x} (hγ : range γ ⊆ R) : pathSign σ γ = 1 ↔ s.1 x γ = 0 := by
  obtain ⟨F, hF, hF'⟩ := exists_isMultiplicative s
  rw [hσ.isMultiplicative.eq_of_forall (fun x y γ _ => hF γ (subset_univ _)) hR (fun m hm => ?_)
    (fun N hNR hN => (hσ.exists_iff hN hNR).symm.trans ((h N hN hNR).trans ?_)) hγ, hF']
  · have h1 := inter_mem (interior_mem_nhds.2 (hσ m hm)) (hR.mem_nhds hm)
    refine ⟨_, h1, (hσ.exists_iff (isOpen_interior.inter hR) inter_subset_right).1
      ⟨σ m, fun z hz => ?_⟩⟩
    have h2 := interior_subset hz.1
    exact h2
  · exact forall₂_congr fun x γ => imp_congr_right fun _ => (hF' γ).symm

end FarTopology.Excision
