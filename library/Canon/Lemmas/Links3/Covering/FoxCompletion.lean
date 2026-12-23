/-
The completion of a dense, locally connected part of a branched covering.
-/
import Canon.Lemmas.Links3.Covering.ConsistentComponents

/-!
# Recognising the completion of a covering

Let `g : Y → Z` be a proper map from a Hausdorff space such that the components of the preimages of
the open subsets of `Z` form a basis of `Y`, and let `i : X → Y` embed a dense subset that is
locally connected in `Y`.  Then `g` is the completion of `g ∘ i`.

In place of properness it is enough that every consistent choice of components belongs to exactly
one point of `Y`.

## Main results

* `Published3.FoxCompletion.exists_homeomorph_of_existsUnique`,
  `Published3.FoxCompletion.exists_homeomorph`: the space `Y` is homeomorphic to the completion,
  over `Z` and under `X`.
-/

open Set Topology TopologicalSpace

namespace Published3.FoxCompletion

universe u v w

variable {X : Type u} {Y : Type w} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {g : Y → Z} {i : X → Y}

/-- The preimage of a connected open subset under the inclusion of a dense subset that is locally
connected in the space is connected. -/
theorem isConnected_preimage (hd : DenseRange i)
    (hl : ∀ y, (𝓝 y).HasBasis (fun V => IsOpen V ∧ y ∈ V ∧ IsConnected (i ⁻¹' V)) id) {C : Set Y}
    (hC : IsOpen C) (hc : IsConnected C) : IsConnected (i ⁻¹' C) := by
  have hne : ∀ V : Set Y, IsOpen V → V.Nonempty → (i ⁻¹' V).Nonempty := fun V hV hne =>
    let ⟨x, hx⟩ := hd.exists_mem_open hV hne
    ⟨x, hx⟩
  refine ⟨hne C hC hc.nonempty, isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hd => ?_⟩
  have ho : ∀ w : Set X, IsOpen {y | ∃ V ∈ 𝓝 y, i ⁻¹' V ⊆ w} := fun w =>
    isOpen_iff_mem_nhds.2 fun y ⟨V, hV, hw⟩ =>
      (eventually_mem_nhds_iff.2 hV).mono fun y' hy' => ⟨V, hy', hw⟩
  have h1 : C ⊆ {y | ∃ V ∈ 𝓝 y, i ⁻¹' V ⊆ u} ∪ {y | ∃ V ∈ 𝓝 y, i ⁻¹' V ⊆ v} := by
    intro y hy
    obtain ⟨V, ⟨hVo, hyV, hV⟩, hVC⟩ := (hl y).mem_iff.1 (hC.mem_nhds hy)
    have h2 := isPreconnected_iff_subset_of_disjoint.1 hV.isPreconnected u v hu hv
      ((preimage_mono hVC).trans huv)
      (subset_eq_empty (inter_subset_inter_left _ (preimage_mono hVC)) hd)
    exact h2.imp (fun h => ⟨V, hVo.mem_nhds hyV, h⟩) fun h => ⟨V, hVo.mem_nhds hyV, h⟩
  have h2 : C ∩ ({y | ∃ V ∈ 𝓝 y, i ⁻¹' V ⊆ u} ∩ {y | ∃ V ∈ 𝓝 y, i ⁻¹' V ⊆ v}) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun y ⟨hy, ⟨V, hV, hVu⟩, ⟨V', hV', hVv⟩⟩ => ?_
    obtain ⟨x, hx⟩ := hne (interior (C ∩ (V ∩ V'))) isOpen_interior
      ⟨y, mem_interior_iff_mem_nhds.2 (Filter.inter_mem (hC.mem_nhds hy) (Filter.inter_mem hV hV'))⟩
    have hx' := interior_subset (show i x ∈ _ from hx)
    exact (hd ▸ ⟨hx'.1, hVu hx'.2.1, hVv hx'.2.2⟩ : x ∈ (∅ : Set X))
  exact (isPreconnected_iff_subset_of_disjoint.1 hc.isPreconnected _ _ (ho u) (ho v) h1 h2).imp
    (fun h x hx => let ⟨V, hV, hVu⟩ := h hx; hVu (show i x ∈ V from mem_of_mem_nhds hV))
    fun h x hx => let ⟨V, hV, hVv⟩ := h hx; hVv (show i x ∈ V from mem_of_mem_nhds hV)

/-- The part in `X` of a component of a preimage is a component of the preimage in `X`. -/
theorem preimage_connectedComponentIn (hi : Continuous i) (hd : DenseRange i)
    (hl : ∀ y, (𝓝 y).HasBasis (fun V => IsOpen V ∧ y ∈ V ∧ IsConnected (i ⁻¹' V)) id)
    {F : Set Y} {y : Y} (hy : y ∈ F) (ho : IsOpen (connectedComponentIn F y)) {x : X}
    (hx : i x ∈ connectedComponentIn F y) :
    i ⁻¹' connectedComponentIn F y = connectedComponentIn (i ⁻¹' F) x := by
  have hxF : x ∈ i ⁻¹' F := connectedComponentIn_subset F y hx
  refine Subset.antisymm ?_ fun x' hx' => ?_
  · exact (isConnected_preimage hd hl ho ⟨⟨y, mem_connectedComponentIn hy⟩,
      isPreconnected_connectedComponentIn⟩).isPreconnected.subset_connectedComponentIn hx
        (preimage_mono (connectedComponentIn_subset F y))
  · rw [mem_preimage, connectedComponentIn_eq hx]
    exact (isPreconnected_connectedComponentIn.image i hi.continuousOn).subset_connectedComponentIn
      ⟨x, mem_connectedComponentIn hxF, rfl⟩
      (image_subset_iff.2 (connectedComponentIn_subset _ _)) ⟨x', hx', rfl⟩

/-- The component that a point of the completion has over an open neighbourhood of the point under
it. -/
def component {h : X → Z} (y : FoxCompletion h) (U : Opens Z) (hU : proj h y ∈ U) : Set X :=
  (Subtype.val y).2 ⟨U, hU⟩

/-- Points of the completion agree when they lie over the same point and have the same
components. -/
theorem ext {h : X → Z} {y y' : FoxCompletion h} (h0 : proj h y = proj h y')
    (h1 : ∀ (U : Opens Z) (hU : proj h y ∈ U) (hU' : proj h y' ∈ U),
      component y U hU = component y' U hU') : y = y' := by
  obtain ⟨⟨z, c⟩, hc⟩ := y
  obtain ⟨⟨z', c'⟩, hc'⟩ := y'
  obtain rfl : z = z' := h0
  obtain rfl : c = c' := funext fun U => h1 U.1 U.mem U.mem
  rfl

/-- Equal points of the completion have the same components. -/
theorem component_congr {h : X → Z} {y y' : FoxCompletion h} (hy : y = y') (U : Opens Z)
    (hU : proj h y ∈ U) (hU' : proj h y' ∈ U) : component y U hU = component y' U hU' := by
  subst hy
  rfl

/-- **Recognising the completion**: a map is the completion of its restriction to a dense subset
that is locally connected in the space, if the components of the preimages are a basis of the
topology and each consistent choice of them belongs to exactly one point. -/
theorem exists_homeomorph_of_existsUnique
    (hs : ∀ y, (𝓝 y).HasBasis (fun U : Set Z => IsOpen U ∧ g y ∈ U)
      (fun U => connectedComponentIn (g ⁻¹' U) y))
    (hu : ∀ {z : Z} {K : OpenNhdsOf z → Set Y}, IsConsistent g K → ∃! y, g y = z ∧ ∀ U, y ∈ K U)
    (hi : Continuous i) (hd : DenseRange i)
    (hl : ∀ y, (𝓝 y).HasBasis (fun V => IsOpen V ∧ y ∈ V ∧ IsConnected (i ⁻¹' V)) id) :
    ∃ e : Y ≃ₜ FoxCompletion (g ∘ i), (∀ y, proj _ (e y) = g y) ∧ ∀ x, e (i x) = of _ x := by
  have hsub : ∀ (y : Y) (U : Set Z) (y' : Y), y' ∈ connectedComponentIn (g ⁻¹' U) y → g y' ∈ U :=
    fun y U y' h => connectedComponentIn_subset (g ⁻¹' U) y h
  have ho : ∀ (y : Y) (U : Opens Z), IsOpen (connectedComponentIn (g ⁻¹' U) y) := fun y U =>
    isOpen_connectedComponentIn hs y U.isOpen
  have hx : ∀ (y : Y) (U : OpenNhdsOf (g y)), ∃ x, i x ∈ connectedComponentIn (g ⁻¹' U) y :=
    fun y U => hd.exists_mem_open (ho y U.1) ⟨y, mem_connectedComponentIn U.mem⟩
  -- the point of the completion given by a point of `Y`
  let E : Y → FoxCompletion (g ∘ i) := fun y =>
    ⟨⟨g y, fun U => i ⁻¹' connectedComponentIn (g ⁻¹' U) y⟩, fun U =>
      let ⟨x, hx⟩ := hx y U
      ⟨x, hsub _ _ _ hx, preimage_connectedComponentIn hi hd hl U.mem (ho y U.1) hx⟩,
      fun U V hUV => preimage_mono (connectedComponentIn_mono y (preimage_mono hUV))⟩
  have hE : ∀ y y' (U : Opens Z) (hU : g y ∈ U) (hU' : g y' ∈ U),
      component (E y) U hU = component (E y') U hU' ↔
        y' ∈ connectedComponentIn (g ⁻¹' U) y := by
    intro y y' U hU hU'
    constructor
    · intro h
      obtain ⟨x, hx⟩ : ∃ x, i x ∈ connectedComponentIn (g ⁻¹' U) y := hx y ⟨U, hU⟩
      have hx' : i x ∈ connectedComponentIn (g ⁻¹' U) y' := h.le hx
      rw [connectedComponentIn_eq hx, ← connectedComponentIn_eq hx']
      exact mem_connectedComponentIn hU'
    · intro h
      exact congrArg (i ⁻¹' ·) (connectedComponentIn_eq h)
  have hinj : Function.Injective E := fun y y' h => by
    have h0 : g y = g y' := congrArg (proj _) h
    refine (hu (isConsistent_connectedComponentIn g y)).unique
      ⟨rfl, fun U => mem_connectedComponentIn U.mem⟩ ⟨h0.symm, fun U => ?_⟩
    exact (hE y y' U.1 U.mem (h0 ▸ U.mem)).1 (component_congr h _ _ _)
  have hsurj : Function.Surjective E := fun w => by
    choose x hx hxw using w.2.1
    -- the components in `Y` that contain the given ones
    obtain ⟨y, ⟨hy, hyK⟩, -⟩ := hu (K := fun U => connectedComponentIn (g ⁻¹' U) (i (x U)))
      ⟨fun U => ⟨i (x U), hx U, rfl⟩, fun U V hUV => by
        have h1 : x U ∈ connectedComponentIn (g ∘ i ⁻¹' V) (x V) :=
          hxw V ▸ w.2.2 hUV (hxw U ▸ mem_connectedComponentIn (hx U))
        have h2 : i (x U) ∈ connectedComponentIn (g ⁻¹' V) (i (x V)) :=
          (isPreconnected_connectedComponentIn.image i hi.continuousOn).subset_connectedComponentIn
            ⟨x V, mem_connectedComponentIn (hx V), rfl⟩
            (image_subset_iff.2 (connectedComponentIn_subset _ _)) ⟨x U, h1, rfl⟩
        exact (connectedComponentIn_mono _ (preimage_mono hUV)).trans
          (connectedComponentIn_eq h2).ge⟩
    refine ⟨y, ext hy fun U hU hU' => ?_⟩
    have h1 := connectedComponentIn_eq (hyK ⟨U, hU'⟩)
    refine (preimage_connectedComponentIn hi hd hl hU (ho y U) (x := x ⟨U, hU'⟩) ?_).trans
      (hxw ⟨U, hU'⟩).symm
    exact h1 ▸ mem_connectedComponentIn (hx ⟨U, hU'⟩)
  have hind : IsInducing E := by
    have hcont : Continuous E := by
      refine continuous_generateFrom_iff.2 ?_
      rintro _ ⟨U, K, rfl⟩
      refine isOpen_iff_mem_nhds.2 fun y ⟨hU, hK⟩ => ?_
      filter_upwards [(ho y U).mem_nhds (mem_connectedComponentIn hU)] with y' hy'
      exact ⟨hsub _ _ _ hy', ((hE y y' U hU (hsub _ _ _ hy')).2 hy').symm.trans hK⟩
    refine isInducing_iff_nhds.2 fun y => le_antisymm hcont.continuousAt.le_comap fun N hN => ?_
    obtain ⟨U, ⟨hU, hyU⟩, hUN⟩ := (hs y).mem_iff.1 hN
    have hB : IsOpen {w : FoxCompletion (g ∘ i) | ∃ h : w.1.1 ∈ (⟨U, hU⟩ : Opens Z),
        w.1.2 ⟨⟨U, hU⟩, h⟩ = (E y).1.2 ⟨⟨U, hU⟩, hyU⟩} :=
      isOpen_generateFrom_of_mem ⟨⟨U, hU⟩, _, rfl⟩
    refine Filter.mem_comap.2 ⟨_, hB.mem_nhds ⟨hyU, rfl⟩, ?_⟩
    rintro y' ⟨hyU', h⟩
    exact hUN ((hE y y' ⟨U, hU⟩ hyU hyU').1 h.symm)
  refine ⟨(Equiv.ofBijective E ⟨hinj, hsurj⟩).toHomeomorphOfIsInducing hind, fun y => rfl,
    fun x => ?_⟩
  exact ext rfl fun U hU _ => preimage_connectedComponentIn hi hd hl hU (ho (i x) U)
    (mem_connectedComponentIn hU)

/-- A proper map from a Hausdorff space, with a basis of components of preimages, is the completion
of its restriction to a dense subset that is locally connected in the space. -/
theorem exists_homeomorph [T2Space Y] (hg : IsProperMap g)
    (hs : ∀ y, (𝓝 y).HasBasis (fun U : Set Z => IsOpen U ∧ g y ∈ U)
      (fun U => connectedComponentIn (g ⁻¹' U) y))
    (hi : Continuous i) (hd : DenseRange i)
    (hl : ∀ y, (𝓝 y).HasBasis (fun V => IsOpen V ∧ y ∈ V ∧ IsConnected (i ⁻¹' V)) id) :
    ∃ e : Y ≃ₜ FoxCompletion (g ∘ i), (∀ y, proj _ (e y) = g y) ∧ ∀ x, e (i x) = of _ x :=
  exists_homeomorph_of_existsUnique hs (existsUnique_of_isProperMap hg hs) hi hd hl

end Published3.FoxCompletion
