import Canon.Lemmas.FundamentalGroup.DiscBands
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.DiscFilling
import Canon.Lemmas.Surface.BandModelGeometry
import Canon.Lemmas.Surface.ChainLoop
import Canon.Lemmas.Surface.SurfaceRelator
import Mathlib.GroupTheory.PresentedGroup

/-!
# The fundamental group of the standard closed surface

The fundamental group of the standard closed orientable surface of genus `g` is the group
`⟨a₀, b₀, …, a_{g-1}, b_{g-1} | [a₀, b₀] ⋯ [a_{g-1}, b_{g-1}]⟩`.

For `g ≥ 1` the surface is cut into a disc and a surface with one boundary circle, for which
there is the model `Surface.BandModel.carrier g`: the unit disc with `2 g` crossed bands.

* The model is a marked piece of genus `g` with one boundary circle
  (`Surface.BandModel.isMarked_carrier`), so that by the normal form of marked pieces it is
  homeomorphic to the complement of an open disc of the standard surface, its boundary chain
  `Surface.BandModel.chain g` going to the unit circle of the disc, arc by arc.
* The fundamental group of a disc with bands is free on the bands
  (`FundamentalGroup.exists_mulEquiv_freeGroup_of_disc_bands`), and the isomorphism is computed by a
  multiplicative function on paths: trivial inside the disc, a generator through a band. The
  boundary chain runs through the bands `H`, `V`, `H` backwards, `V` backwards of each handle in
  turn, so the class of the boundary circle is a product of commutators
  (`Surface.map_loop_eq_prod_of_chain`); the automorphism
  `FurtherProofs.DInvariant.Surface.invertRight` of the free group makes it the surface relator.
* Filling the disc divides the group by the normal closure of the class of the boundary circle
  (`FurtherProofs.DInvariant.Surface.existsUnique_monoidHom_of_compl_disc`).

For `g = 0` the surface is the sphere, which is simply connected, and the relator is trivial.

## Main statements

* `FurtherProofs.DInvariant.Surface.BandModel.exists_mulEquiv_circleLoop`: the boundary circle of
  the model is the surface relator in suitable free generators of its group.
* `FurtherProofs.DInvariant.Surface.nonempty_fundamentalGroup_standard_mulEquiv`: the fundamental
  group of `Surface.standard g` is isomorphic to `PresentedGroup {Surface.surfaceRelator g}`. -/

open Set Function Metric MulOpposite Topology

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open BandModel

/-! ### The model -/

namespace BandModel

/-- The arcs of the unit circle lie in the disc of the model. -/
theorem range_arc_subset {g : ℕ} (i : Fin g) (k : ℕ) : range (arc g i
    k) ⊆ range BandModel.disc := by
  rintro _ ⟨t, rfl⟩
  exact ⟨_, rfl⟩

/-- Every arc of the boundary chain of the model starts on the disc. -/
theorem chain_apply_zero_mem {g : ℕ} (a : C(unitInterval, ℂ × ℝ)) (ha : a ∈ chain g) :
    a 0 ∈ range BandModel.disc := by
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 ha
  have hH : ∀ p : unitInterval × unitInterval, p.2 = 0 ∨ p.2 = 1 → bandH g i p ∈ range BandModel.disc :=
    fun p hp => ((range_bandH_inter_range_disc g i).symm ▸ mem_image_of_mem _ hp :
      bandH g i p ∈ range (bandH g i) ∩ range BandModel.disc).2
  have hV : ∀ p : unitInterval × unitInterval, p.2 = 0 ∨ p.2 = 1 → bandV g i p ∈ range BandModel.disc :=
    fun p hp => ((range_bandV_inter_range_disc g i).symm ▸ mem_image_of_mem _ hp :
      bandV g i p ∈ range (bandV g i) ∩ range BandModel.disc).2
  simp only [handleChain, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hH _ (Or.inl rfl)
  · exact range_arc_subset i 5 ⟨0, rfl⟩
  · exact hV _ (Or.inr (by simp [squareLeft]))
  · exact range_arc_subset i 3 ⟨0, rfl⟩
  · exact hH _ (Or.inr (by simp [squareLeft]))
  · exact range_arc_subset i 1 ⟨0, rfl⟩
  · exact hV _ (Or.inl rfl)
  · exact range_arc_subset i 7 ⟨0, rfl⟩

end BandModel

/-! ### The word of the boundary circle -/

/-- The automorphism of the free group on `aᵢ`, `bᵢ` that inverts the `bᵢ`. -/
def invertRight (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) ≃* FreeGroup (Fin g ⊕ Fin g) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift (Sum.elim (fun j => FreeGroup.of (Sum.inl j))
      fun j => (FreeGroup.of (Sum.inr j))⁻¹))
    (FreeGroup.lift (Sum.elim (fun j => FreeGroup.of (Sum.inl j))
      fun j => (FreeGroup.of (Sum.inr j))⁻¹))
    (by ext x; cases x <;> simp) (by ext x; cases x <;> simp)

/-- The commutator of the handle `j` with the second generator inverted. -/
def twistedCommutator (g : ℕ) (j : Fin g) : FreeGroup (Fin g ⊕ Fin g) :=
  FreeGroup.of (Sum.inl j) * (FreeGroup.of (Sum.inr j))⁻¹ * (FreeGroup.of (Sum.inl j))⁻¹ *
    FreeGroup.of (Sum.inr j)

/-- Inverting the second generator turns the twisted commutator of a handle into its
commutator. -/
theorem invertRight_twistedCommutator (g : ℕ) (j : Fin g) :
    invertRight g (twistedCommutator g j) =
      FreeGroup.of (Sum.inl j) * FreeGroup.of (Sum.inr j) * (FreeGroup.of (Sum.inl j))⁻¹ *
        (FreeGroup.of (Sum.inr j))⁻¹ := by
  simp [twistedCommutator, invertRight]

/-- Inverting the second generators turns the product of the twisted commutators into the
surface relator. -/
theorem invertRight_prod_twistedCommutator (g : ℕ) :
    invertRight g
        ((List.finRange g).map fun i : Fin g => twistedCommutator g i.rev).reverse.prod =
      surfaceRelator g := by
  have h1 : ((List.finRange g).map fun i : Fin g => twistedCommutator g i.rev).reverse =
      (List.finRange g).map (twistedCommutator g) := by
    rw [← List.map_reverse, List.finRange_reverse, List.map_map]
    exact List.map_congr_left fun i _ => by simp
  rw [h1, map_list_prod, List.map_map, surfaceRelator, List.ofFn_eq_map]
  exact congrArg List.prod
    (List.map_congr_left fun i _ => invertRight_twistedCommutator g i)

/-! ### Paths along arcs -/

/-- The path of a subspace along an arc inside it. -/
def arcPath {X : Type*} [TopologicalSpace X] {A : Set X} (c : C(unitInterval, X))
    (hc : range c ⊆ A) : Path (⟨c 0, hc ⟨0, rfl⟩⟩ : ↥A) ⟨c 1, hc ⟨1, rfl⟩⟩ where
  toFun t := ⟨c t, hc ⟨t, rfl⟩⟩
  continuous_toFun := c.continuous.subtype_mk _
  source' := rfl
  target' := rfl

/-! ### Dividing by one relator -/

/-- A group with the universal property of the quotient of a free group by the normal closure of
one element is the presented group, by an isomorphism that commutes with the two quotient
maps. -/
theorem exists_mulEquiv_presentedGroup_of_existsUnique {α : Type*} {G₀ G : Type*} [Group G₀]
    [Group G] (ψ : G₀ ≃* FreeGroup α) (j : G₀ →* G) (γ : G₀) (hγ : j γ = 1)
    (huniv : ∀ f : G₀ →* PresentedGroup {ψ γ}, f γ = 1 →
      ∃ Ψ : G →* PresentedGroup {ψ γ}, Ψ.comp j = f)
    (hext : ∀ Ψ₁ Ψ₂ : G →* G, Ψ₁.comp j = Ψ₂.comp j → Ψ₁ = Ψ₂) :
    ∃ e : G ≃* PresentedGroup {ψ γ}, ∀ a, e (j a) = PresentedGroup.mk {ψ γ} (ψ a) := by
  -- the map to the presented group
  have hf : ((PresentedGroup.mk {ψ γ}).comp ψ.toMonoidHom) γ = 1 := by
    show PresentedGroup.mk {ψ γ} (ψ γ) = 1
    exact (PresentedGroup.mk_eq_one_iff).2 (Subgroup.subset_normalClosure rfl)
  obtain ⟨Ψ, hΨ⟩ := huniv _ hf
  -- the map back
  have hrel : ∀ r ∈ ({ψ γ} : Set (FreeGroup α)),
      FreeGroup.lift (fun a => j (ψ.symm (FreeGroup.of a))) r = 1 := by
    intro r hr
    rw [mem_singleton_iff.1 hr]
    have h1 : (FreeGroup.lift fun a => j (ψ.symm (FreeGroup.of a))) =
        j.comp ψ.symm.toMonoidHom := by
      ext a
      simp
    rw [h1]
    simpa using hγ
  let Θ : PresentedGroup {ψ γ} →* G := PresentedGroup.toGroup hrel
  have hΘ : ∀ a : G₀, Θ (PresentedGroup.mk {ψ γ} (ψ a)) = j a := by
    intro a
    have h1 : (Θ.comp (PresentedGroup.mk {ψ γ})).comp ψ.toMonoidHom = j := by
      have h2 : Θ.comp (PresentedGroup.mk {ψ γ}) = j.comp ψ.symm.toMonoidHom := by
        ext x
        exact PresentedGroup.toGroup.of hrel
      rw [h2]
      ext x
      simp
    exact DFunLike.congr_fun h1 a
  refine ⟨MonoidHom.toMulEquiv Ψ Θ ?_ ?_, fun a => DFunLike.congr_fun hΨ a⟩
  · refine hext _ _ ?_
    ext a
    have h1 : Ψ (j a) = PresentedGroup.mk {ψ γ} (ψ a) := DFunLike.congr_fun hΨ a
    simp [h1, hΘ]
  · ext x
    have h1 : Ψ (j (ψ.symm (FreeGroup.of x))) =
        PresentedGroup.mk {ψ γ} (ψ (ψ.symm (FreeGroup.of x))) := DFunLike.congr_fun hΨ _
    show Ψ (Θ (PresentedGroup.of x)) = PresentedGroup.of x
    have h2 : Θ (PresentedGroup.of x) = j (ψ.symm (FreeGroup.of x)) :=
      PresentedGroup.toGroup.of hrel
    rw [h2, h1, MulEquiv.apply_symm_apply]
    rfl

/-- A group with the universal property of the quotient of a free group by the normal closure of
one element is the presented group. -/
theorem nonempty_mulEquiv_presentedGroup_of_existsUnique {α : Type*} {G₀ G : Type*} [Group G₀]
    [Group G] (ψ : G₀ ≃* FreeGroup α) (j : G₀ →* G) (γ : G₀) (hγ : j γ = 1)
    (huniv : ∀ f : G₀ →* PresentedGroup {ψ γ}, f γ = 1 →
      ∃ Ψ : G →* PresentedGroup {ψ γ}, Ψ.comp j = f)
    (hext : ∀ Ψ₁ Ψ₂ : G →* G, Ψ₁.comp j = Ψ₂.comp j → Ψ₁ = Ψ₂) :
    Nonempty (G ≃* PresentedGroup {ψ γ}) :=
  let ⟨e, _⟩ := exists_mulEquiv_presentedGroup_of_existsUnique ψ j γ hγ huniv hext
  ⟨e⟩

/-! ### The fundamental group -/

/-- The fundamental group of the model is free on `2 g` generators in which a circle running
once through the boundary chain is the surface relator. -/
theorem BandModel.exists_mulEquiv_circleLoop {g : ℕ} (hg : 0 < g) (c : C(Circle, ↥(carrier g)))
    (hc : ∀ (i : ℕ) (hi : i < (chain g).length) (s : unitInterval),
      (c (Circle.exp (2 * Real.pi * ((i + s) / (chain g).length))) : ℂ × ℝ) = (chain g)[i] s) :
    ∃ e : FundamentalGroup ↥(carrier g) (c 1) ≃* FreeGroup (Fin g ⊕ Fin g),
      e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop c))) =
        surfaceRelator g := by
  classical
  have hM := isMarked_carrier hg
  -- the loop once around the boundary circle
  let lp : Path (c 1) (c 1) := FundamentalGroup.circleLoop c
  have hne : chain g ≠ [] := by
    intro h
    have := hM.isClosedChain.two_le
    rw [h] at this
    simp at this
  -- the loop runs through the chain
  have hγ : ∀ (i : ℕ) (hi : i < (chain g).length) (s t : unitInterval),
      (t : ℝ) = (i + s) / (chain g).length →
        ((lp t : ↥(carrier g)) : ℂ × ℝ) = (chain g)[i] s := by
    intro i hi s t ht
    show ((c (Circle.exp (2 * Real.pi * t)) : ↥(carrier g)) : ℂ × ℝ) = _
    rw [ht]
    exact hc i hi s
  -- the base point lies in the disc
  have hbase : ((c 1 : ↥(carrier g)) : ℂ × ℝ) ∈ range BandModel.disc := by
    have h0 : 0 < (chain g).length := List.length_pos_iff.2 hne
    have h1 := hγ 0 h0 0 0 (by simp)
    have h2 : (lp 0 : ↥(carrier g)) = c 1 := lp.source
    rw [h2] at h1
    rw [h1]
    exact chain_apply_zero_mem _ (List.getElem_mem h0)
  -- the fundamental group of the model is free
  have hq : ∀ x, Injective (band g x) := by
    rintro (j | j)
    · exact injective_bandV g _
    · exact injective_bandH g _
  have hdisj : ∀ x x', x ≠ x' → Disjoint (range (band g x)) (range (band g x')) := by
    rintro (j | j) (j' | j') h
    · exact disjoint_range_bandV g fun e => h (by rw [Fin.rev_inj.1 e])
    · exact (disjoint_range_bandH_bandV g _ _).symm
    · exact disjoint_range_bandH_bandV g _ _
    · exact disjoint_range_bandH g fun e => h (by rw [Fin.rev_inj.1 e])
  have hqC : ∀ x, range (band g x) ∩ range BandModel.disc = band g x '' {p | p.2 = 0 ∨ p.2 =
      1} := by
    rintro (j | j)
    · exact range_bandV_inter_range_disc g _
    · exact range_bandH_inter_range_disc g _
  obtain ⟨ψ, Ψ, hmul, hhom, hΨC, hΨq, hψ⟩ :=
    FundamentalGroup.exists_mulEquiv_freeGroup_of_disc_bands (isCompact_range
        BandModel.disc.continuous)
      isSimplyConnected_range_disc (band g) hq hdisj hqC hbase
  -- the values on the arcs of the chain
  let val : C(unitInterval, ℂ × ℝ) → (FreeGroup (Fin g ⊕ Fin g))ᵐᵒᵖ := fun a =>
    if h : range a ⊆ carrier g then Ψ _ _ (arcPath a h) else 1
  have hval : ∀ a ∈ chain g, ∀ {x x' : ↥(carrier g)} (p : Path x x'),
      (∀ t, (p t : ℂ × ℝ) = a t) → Ψ _ _ p = val a := by
    intro a ha x x' p hp
    have h : range a ⊆ carrier g := hM.subset a ha
    simp only [val, dif_pos h]
    exact VanKampen.congr_of_forall_eq Ψ p (arcPath a h) fun t => Subtype.ext (hp t)
  have hprod := map_loop_eq_prod_of_chain Ψ hmul hhom (chain g) hne val hval lp hγ
  have hsubA : ∀ (i : Fin g) (k : ℕ), range (arc g i k) ⊆ carrier g := fun i k =>
    (range_arc_subset i k).trans subset_union_left
  have hsubH : ∀ i : Fin g, range (bandH g i) ⊆ carrier g := fun i =>
    subset_union_of_subset_right (subset_iUnion_of_subset (Sum.inr i.rev)
      (by simp [band])) _
  have hsubV : ∀ i : Fin g, range (bandV g i) ⊆ carrier g := fun i =>
    subset_union_of_subset_right (subset_iUnion_of_subset (Sum.inl i.rev)
      (by simp [band])) _
  have hvarc : ∀ (i : Fin g) (k : ℕ), val (arc g i k) = 1 := fun i k => by
    simp only [val, dif_pos (hsubA i k)]
    exact hΨC _ fun t => range_arc_subset i k ⟨t, rfl⟩
  have hvHr : ∀ i : Fin g, val ((bandH g i).comp squareRight) =
      op (FreeGroup.of (Sum.inr i.rev)) := fun i => by
    have h : range ((bandH g i).comp squareRight) ⊆ carrier g := by
      rintro _ ⟨t, rfl⟩
      exact hsubH i ⟨_, rfl⟩
    simp only [val, dif_pos h]
    exact hΨq (Sum.inr i.rev) 1 _ fun t => by
      rw [show band g (Sum.inr i.rev) = bandH g i by simp [band]]
      rfl
  have hvHl : ∀ i : Fin g, val ((bandH g i).comp squareLeft) =
      (op (FreeGroup.of (Sum.inr i.rev)))⁻¹ := fun i => by
    have h : range ((bandH g i).comp squareLeft) ⊆ carrier g := by
      rintro _ ⟨t, rfl⟩
      exact hsubH i ⟨_, rfl⟩
    simp only [val, dif_pos h]
    have h2 := hΨq (Sum.inr i.rev) 0 (arcPath _ h).symm fun t => by
      rw [show band g (Sum.inr i.rev) = bandH g i by simp [band]]
      show bandH g i (0, unitInterval.symm (unitInterval.symm t)) = _
      rw [unitInterval.symm_symm]
    have h3 : Ψ _ _ (arcPath _ h).symm = (Ψ _ _ (arcPath _ h))⁻¹ :=
      VanKampen.map_symm_of_mul hmul hhom _
    exact inv_eq_iff_eq_inv.1 (h3.symm.trans h2)
  have hvVr : ∀ i : Fin g, val ((bandV g i).comp squareRight) =
      op (FreeGroup.of (Sum.inl i.rev)) := fun i => by
    have h : range ((bandV g i).comp squareRight) ⊆ carrier g := by
      rintro _ ⟨t, rfl⟩
      exact hsubV i ⟨_, rfl⟩
    simp only [val, dif_pos h]
    exact hΨq (Sum.inl i.rev) 1 _ fun t => by
      rw [show band g (Sum.inl i.rev) = bandV g i by simp [band]]
      rfl
  have hvVl : ∀ i : Fin g, val ((bandV g i).comp squareLeft) =
      (op (FreeGroup.of (Sum.inl i.rev)))⁻¹ := fun i => by
    have h : range ((bandV g i).comp squareLeft) ⊆ carrier g := by
      rintro _ ⟨t, rfl⟩
      exact hsubV i ⟨_, rfl⟩
    simp only [val, dif_pos h]
    have h2 := hΨq (Sum.inl i.rev) 0 (arcPath _ h).symm fun t => by
      rw [show band g (Sum.inl i.rev) = bandV g i by simp [band]]
      show bandV g i (0, unitInterval.symm (unitInterval.symm t)) = _
      rw [unitInterval.symm_symm]
    have h3 : Ψ _ _ (arcPath _ h).symm = (Ψ _ _ (arcPath _ h))⁻¹ :=
      VanKampen.map_symm_of_mul hmul hhom _
    exact inv_eq_iff_eq_inv.1 (h3.symm.trans h2)
  have hword : ((chain g).map val).prod =
      ((List.finRange g).map fun i : Fin g => op (twistedCommutator g i.rev)).prod := by
    rw [chain, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, handleChain, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, hvarc, hvHr, hvHl, hvVr, hvVl, twistedCommutator, op_mul, op_inv, mul_one,
      one_mul, mul_assoc]
  have hψlp : ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk lp)) =
      ((List.finRange g).map fun i : Fin g => twistedCommutator g i.rev).reverse.prod := by
    have h3 : ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk lp)) =
        unop (Ψ (c 1) (c 1) lp) := hψ lp
    rw [h3, hprod, hword, MulOpposite.unop_list_prod, List.map_map]
    rfl
  -- the isomorphism that carries the boundary loop to the surface relator
  have hψ' : (ψ.trans (invertRight g)) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk lp)) = surfaceRelator g := by
    show invertRight g (ψ _) = _
    rw [hψlp, invertRight_prod_twistedCommutator]
  exact ⟨ψ.trans (invertRight g), hψ'⟩

/-- The fundamental group of the standard surface of genus `g ≥ 1`. -/
theorem nonempty_fundamentalGroup_standard_mulEquiv_of_pos {g : ℕ} (hg : 0 < g)
    (y : standard g) :
    Nonempty (FundamentalGroup (standard g) y ≃* PresentedGroup {surfaceRelator g}) := by
  classical
  -- the model and its normal form
  have hM := BandModel.isMarked_carrier hg
  obtain ⟨D, Hh, hD, -, hH⟩ := hM.exists_homeomorph_compl_discs
  have hDinj := (hD 0).injective
  have hset : (⋃ j, D j '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = D 0 '' ball 0 1 := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      rwa [show j = 0 from Fin.ext (by omega)] at hj
    · exact fun h => ⟨0, h⟩
  have hmem : ∀ z : Circle, (D 0 (circlePlane z)) ∈
      (⋃ j, D j '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
    intro z
    rw [hset]
    rintro ⟨v, hv, hvz⟩
    rw [hDinj hvz, mem_ball_zero_iff, norm_circlePlane] at hv
    exact lt_irrefl _ hv
  -- the inclusion of the model and its boundary circle
  let ι : C(↥(carrier g), standard g) := ⟨fun a => (Hh a : standard g), by fun_prop⟩
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp Hh.isEmbedding
  have hrange : range ι = (D 0 '' ball 0 1)ᶜ := by
    rw [← hset]
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact (Hh a).2
    · intro hx
      exact ⟨Hh.symm ⟨x, hx⟩, by simp [ι]⟩
  let c : C(Circle, ↥(carrier g)) :=
    ⟨fun z => Hh.symm ⟨D 0 (circlePlane z), hmem z⟩,
      Hh.symm.continuous.comp (Continuous.subtype_mk
        ((hD 0).continuous.comp continuous_circlePlane) _)⟩
  have hc : ∀ z, ι (c z) = D 0 (circlePlane z) := fun z => by simp [ι, c]
  -- the loop once around the boundary circle
  let lp : Path (c 1) (c 1) := FundamentalGroup.circleLoop c
  obtain ⟨ψ, hψ'⟩ := BandModel.exists_mulEquiv_circleLoop hg c fun i hi s => by
    have hs : (chain g)[i] s ∈ carrier g := hM.subset _ (List.getElem_mem hi) ⟨s, rfl⟩
    have h2 : c (Circle.exp (2 * Real.pi * ((i + s) / (chain g).length))) =
        ⟨(chain g)[i] s, hs⟩ := by
      show Hh.symm ⟨D 0 (circlePlane _), hmem _⟩ = _
      rw [Homeomorph.symm_apply_eq]
      refine Subtype.ext ?_
      rw [hH i hi s hs, mul_div_assoc]
    rw [h2]
  -- filling the disc
  have : PathConnectedSpace ↥(carrier g) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_carrier g)
  obtain ⟨hkill, hfill⟩ := existsUnique_monoidHom_of_compl_disc (D 0) (hD 0) ι hι hrange c hc
    lp fun _ => rfl
  have key := nonempty_mulEquiv_presentedGroup_of_existsUnique ψ
    (FundamentalGroup.map ι (c 1)) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk lp))
    hkill (fun f hf => (hfill f hf).exists) (fun Ψ₁ Ψ₂ h =>
      (hfill (Ψ₂.comp (FundamentalGroup.map ι (c 1)))
        (by rw [MonoidHom.comp_apply, hkill]; exact map_one Ψ₂)).unique h rfl)
  rw [hψ'] at key
  obtain ⟨e⟩ := key
  -- the base point
  have : PathConnectedSpace (standard g) :=
    isPathConnected_iff_pathConnectedSpace.1 (StandardModel.isPathConnected_carrier g)
  obtain ⟨p⟩ := (PathConnectedSpace.joined y (ι (c 1)))
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPath p).trans e⟩

/-- The sphere: the fundamental group of the standard surface of genus zero is trivial, and so
is the group presented by the empty relator. -/
theorem nonempty_fundamentalGroup_standard_zero_mulEquiv (y : standard 0) :
    Nonempty (FundamentalGroup (standard 0) y ≃* PresentedGroup {surfaceRelator 0}) := by
  have h1 : SimplyConnectedSpace (standard 0) := by
    rw [standard_zero_eq_sphere]
    exact EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have h2 : Subsingleton (FundamentalGroup (standard 0) y) := by
    refine ⟨fun β β' => ?_⟩
    induction β using Quotient.inductionOn with | _ l =>
    induction β' using Quotient.inductionOn with | _ l' =>
    exact Quotient.sound (SimplyConnectedSpace.paths_homotopic l l')
  have h3 : Subsingleton (PresentedGroup {surfaceRelator 0}) :=
    (PresentedGroup.mk_surjective _).subsingleton
  have : Unique (FundamentalGroup (standard 0) y) := uniqueOfSubsingleton 1
  have : Unique (PresentedGroup {surfaceRelator 0}) := uniqueOfSubsingleton 1
  exact ⟨MulEquiv.ofUnique⟩

/-- **The fundamental group of the standard closed surface of genus `g`** is the group
`⟨a₀, b₀, …, a_{g-1}, b_{g-1} | [a₀, b₀] ⋯ [a_{g-1}, b_{g-1}]⟩`. -/
theorem nonempty_fundamentalGroup_standard_mulEquiv (g : ℕ) (y : standard g) :
    Nonempty (FundamentalGroup (standard g) y ≃* PresentedGroup {surfaceRelator g}) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact nonempty_fundamentalGroup_standard_zero_mulEquiv y
  · exact nonempty_fundamentalGroup_standard_mulEquiv_of_pos hg y

end FurtherProofs.DInvariant.Surface
