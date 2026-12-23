/-
Surgery on a null clasper keeps null-homologous loops null-homologous.
-/
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.FurtherTheory.NullMove.Existence
import Canon.Lemmas.FurtherTheory.NullMove.OffKnot
import Canon.Lemmas.FurtherNotions.NullClaspers.Cores
import Canon.Lemmas.FurtherNotions.NullClaspers.Meridians
import Canon.Lemmas.StatementNotions.NullType.Restrict

/-!
# Surgery on a null clasper and null-homologous loops

Surgery on a connected clasper with null-homologous leaves carries the null-homologous loops which
miss the cores of its solid tori to null-homologous ones, and so does surgery at some of its edges.
So a null clasper for a knot stays null after surgery on another connected null clasper away from
it.

## Main results

* `FurtherNotions.NullClaspers.isNullLoop_comp_of_meridian`: maps of the complement of a link which
  carry the meridians to null-homologous loops.
* `FurtherNotions.NullClaspers.isNullLoop_of_isConnected`: surgery on a clasper with null-homologous
  leaves.
* `FurtherNotions.NullClaspers.isNullLoop_of_isNullClasper`: surgery on a null clasper for a knot.
* `FurtherNotions.NullClaspers.isNullClasper_image`: other null claspers stay null.
* `FurtherNotions.NullClaspers.isNullClasper_of_edges`: the other edges after surgery at some of them.
-/

open Set Clasper FundamentalGroup TopologicalSpace
open FurtherTheory.NullMove StatementNotions.NullType
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherNotions.NullClaspers

/-- A null-homologous loop is killed by every homomorphism with commutative image. -/
theorem IsNullLoop.killsLoop {X : Type*} [TopologicalSpace X] {ℓ : C(Circle, X)}
    (h : IsNullLoop ℓ) {x : X} {G : Type*} [Group G] {φ : FundamentalGroup X x →* G}
    (hφ : ∀ g g', φ g * φ g' = φ g' * φ g) : KillsLoop φ ℓ :=
  fun g hg => apply_eq_one_of_mem_commutator hφ (h x g hg)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Let a map of the complement of a link carry the meridians to null-homologous loops.  Then it
carries every loop which is null-homologous in the manifold to a null-homologous one. -/
theorem isNullLoop_comp_of_meridian [PathConnectedSpace M] {Y : Type*} [TopologicalSpace Y] {c : ℕ}
    {L : Knot.Link (𝓡 3) M c} (T : Knot.Tube L) (F : C(L.complementOf Finset.univ, Y))
    (hm : ∀ j, IsNullLoop (F.comp (T.meridianOf Finset.univ j)))
    {ℓ : C(Circle, L.complementOf Finset.univ)}
    (hℓ : IsNullLoop ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(L.complementOf Finset.univ, M)).comp ℓ)) : IsNullLoop (F.comp ℓ) := by
  have : PathConnectedSpace (L.complementOf Finset.univ) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf Finset.univ)
  obtain ⟨ψ, hψ⟩ := T.exists_monoidHom_comp_map_inclusionOf (Finset.empty_subset Finset.univ)
    ((Abelianization.of (G := FundamentalGroup Y (F (ℓ 1)))).comp (FundamentalGroup.map F (ℓ 1)))
    fun j _ _ => KillsLoop.comp_map F ((hm j).killsLoop fun _ _ => mul_comm _ _)
  let Ψ : L.complementOf ∅ ≃ₜ M :=
    (Homeomorph.setCongr L.coe_complementOf_empty).trans (Homeomorph.Set.univ M)
  have h1 : IsNullLoop ((L.inclusionOf (Finset.empty_subset Finset.univ)).comp ℓ) :=
    hℓ.comp (Ψ.symm : C(M, L.complementOf ∅))
  refine isNullLoop_of_abelianization (KillsLoop.of_comp_map F
    (ψ := Abelianization.of (G := FundamentalGroup Y (F (ℓ 1)))) ?_ _
    (representsLoop_fromPath _ _ fun _ => rfl))
  rw [← hψ]
  exact KillsLoop.comp_map _ (h1.killsLoop fun _ _ => mul_comm _ _)

variable [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {f : M → N}

section Clasper

variable {γ : Set M} {C : GraphClasper o γ} {U : Set M} {κ : Fin C.numEdges × Bool → ℝ × ℂ → M}

omit [T2Space M] in
/-- The points of the solid tori of a clasper depend continuously on the point of the circle and on
that of the disc. -/
theorem continuous_tube (hκ : C.IsSurgeryTube U κ) (x : Fin C.numEdges × Bool) {X : Type*}
    [TopologicalSpace X] {a : X → Circle} {w : X → ℂ} (ha : Continuous a) (hw : Continuous w)
    (hn : ∀ p, ‖w p‖ ≤ 1) : Continuous fun p => κ x ((a p : ℂ).arg, w p) := by
  obtain ⟨ends, twist, χ, h, -, hκχ⟩ := hκ
  obtain ⟨y, rfl⟩ := ends.surjective x
  exact ((h.1 (endConstituent y)).continuousOn.comp_continuous
    ((contDiff_slotRot (endSlot y)).continuous.comp (continuous_stdTube_arg ha hw)) fun p =>
      slotRot_stdTube_mem_chartDomain_of_norm_le_two y _ ((hn p).trans one_le_two)).congr
        fun p => (hκχ y _ _ (hn p)).symm

/-- **Surgery at some edges of a clasper with null-homologous leaves** keeps null-homologous loops
null-homologous.  The clasper is connected, without disk-leaves and with a node; the leaves are
null-homologous when the cores of the solid tori are. -/
theorem isNullLoop_of_isConnected [PathConnectedSpace M] (hC : IsConnected C.carrier)
    (hd : C.numDiskLeaves = 0) (hn : 0 < C.numNodes) (hκ : C.IsSurgeryTube U κ)
    (hl : ∀ x (c : C(Circle, M)), (∀ z : Circle, c z = κ x ((z : ℂ).arg, 0)) → IsNullLoop c)
    {ι : Type*} {g : ι → Fin C.numEdges × Bool} {Z : Set (Fin C.numEdges)}
    (hg : ∀ y, y ∈ range g ↔ y.1 ∈ Z) {ν : ι → ℝ × ℂ → N}
    (hF : IsFramedSurgery o (fun i => κ (g i)) oN f ν) {ℓ : C(Circle, M)} (hℓ : IsNullLoop ℓ)
    (hav : ∀ z, ℓ z ∉ GraphClasper.tubeCores κ) {ℓ' : C(Circle, N)} (h' : ∀ z, ℓ' z = f (ℓ z)) :
    IsNullLoop ℓ' := by
  obtain ⟨c, e₀, L, T, hT₀, -⟩ := exists_tube (fun _ : Unit => hκ)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  let e : Fin c ≃ Fin C.numEdges × Bool := e₀.trans (Equiv.uniqueSigma _)
  have hT : ∀ j t w, ‖w‖ ≤ 1 → T j (t, w) = κ (e j) (t, w) := hT₀
  have hsub : GraphClasper.tubeCores (fun i => κ (g i)) ⊆ GraphClasper.tubeCores κ :=
    iUnion_subset fun i => subset_iUnion (fun x => range fun t : ℝ => κ x (t, 0)) (g i)
  have hcore : ∀ p : L.complementOf Finset.univ, (p : M) ∉ GraphClasper.tubeCores κ :=
    fun p hp => by
      obtain ⟨x, t, hx⟩ := mem_iUnion.1 hp
      refine (L.mem_complementOf _ _).1 p.2 (e.symm x) (Finset.mem_univ _) t ?_
      rw [← hx, ← T.core, hT _ _ _ (by simp), e.apply_symm_apply]
  let F : C(L.complementOf Finset.univ, N) := ⟨fun p => f p,
    hF.2.1.continuousOn.comp_continuous continuous_subtype_val fun p hp => hcore p (hsub hp)⟩
  obtain ⟨ends, twist, χ, hat, -, hκχ⟩ := id hκ
  have hnull : HasNullLeaves χ := fun l c hc => by
    let i : C((⊤ : Opens M), M) := ⟨Subtype.val, continuous_subtype_val⟩
    let d : C(Circle, (⊤ : Opens M)) :=
      ⟨fun z => ⟨_, mem_univ _⟩, (continuous_tube hκ (ends (Sum.inl l)) continuous_id
        (w := fun _ => 0) continuous_const fun _ => by simp).subtype_mk _⟩
    let d' : C(Circle, (⊤ : Opens M)) := ⟨fun z => ⟨c z, mem_univ _⟩, c.continuous.subtype_mk _⟩
    have h1 : d.Homotopic d' := homotopic_core_leaf hat (fun _ _ => mem_univ _)
      (fun z => (hκχ (Sum.inl l) _ 0 (by simp)).trans (congrArg _ (slotRot_zero_apply _))) hc
    exact (hl _ (i.comp d) fun _ => rfl).of_homotopic ((ContinuousMap.Homotopic.refl i).comp h1)
  have hmem : ∀ z, ℓ z ∈ L.complementOf Finset.univ := fun z =>
    (L.mem_complementOf _ _).2 fun j _ t ht => hav z (mem_iUnion.2 ⟨e j, t, by
      rw [← ht, ← T.core, hT _ _ _ (by simp)]⟩)
  have key := isNullLoop_comp_of_meridian T F (fun j => ?_)
    (ℓ := ⟨fun z => ⟨ℓ z, hmem z⟩, ℓ.continuous.subtype_mk _⟩) hℓ
  · convert key using 1
    exact ContinuousMap.ext h'
  have : PathConnectedSpace (L.complementOf Finset.univ) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf Finset.univ)
  refine isNullLoop_of_abelianization (KillsLoop.of_comp_map F
    (killsLoop_meridian_of_edges hat (hat.connected_incidenceGraph hC) hd hn hnull T e
      (fun j x t w hj hw => ?_) Z (fun j hj => ?_) (fun j hj ℓ hℓ => ?_) j) _
    (representsLoop_fromPath _ _ fun _ => rfl))
  · rw [hT j t w hw, hj]
    exact hκχ x t w hw
  · -- a meridian at another edge bounds a disc
    have hn : ∀ p : unitInterval × Circle, ‖((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)‖ ≤ 1 :=
      fun p => by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [p.1.2.2])]
        linarith [p.1.2.1]
    have hav' : ∀ p : unitInterval × Circle, κ (e j) (0, ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)) ∉
        GraphClasper.tubeCores fun i => κ (g i) := fun p hp => by
      obtain ⟨i, t, hi⟩ := mem_iUnion.1 hp
      exact hj ((hg _).1 ⟨i, ((hκ.isFramedTubes.apply_eq_iff (by simp) (hn p)).1 hi).1⟩)
    refine KillsLoop.comp_map F (killsLoop_of_nullhomotopic _ ⟨f (κ (e j) (0, 0)), ⟨{
      toFun := fun p => f (κ (e j) (0, ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)))
      continuous_toFun := hF.2.1.continuousOn.comp_continuous
        ((hκ.isFramedTubes.2.1 (e j)).continuousOn.comp_continuous (by fun_prop)
          fun p => ⟨mem_univ _, mem_closedBall_zero_iff.2 (hn p)⟩) hav'
      map_zero_left := fun z => ?_
      map_one_left := fun z => by simp }⟩⟩)
    show f (κ (e j) (0, ((1 - ((0 : unitInterval) : ℝ) : ℝ) : ℂ) * (z : ℂ))) = f (T j (0, z))
    rw [hT j 0 z (Circle.norm_coe z).le]
    simp
  · -- a parallel at an edge of the surgery bounds a disc in a new solid torus
    obtain ⟨i, hi⟩ := (hg (e j)).2 hj
    have hc : ∀ r : C(unitInterval × Circle, ℂ), Continuous fun p : unitInterval × Circle =>
        T j (((p.2 : Circle) : ℂ).arg, r p) := fun r =>
      ((T.continuous_apply_int_mul_arg j 1).comp
        (continuous_snd.prodMk r.continuous)).congr fun p => by simp
    have hr : ∀ p : unitInterval × Circle, (1 - ((p.1 : ℝ) : ℂ) / 2) ≠ 0 := fun p hp => by
      have h1 := congrArg Complex.re hp
      have h2 := p.1.2.2
      norm_num at h1
      linarith
    let H : C(unitInterval × Circle, L.complementOf Finset.univ) :=
      ⟨fun p => ⟨T j (((p.2 : Circle) : ℂ).arg, 1 - ((p.1 : ℝ) : ℂ) / 2),
        T.apply_mem_complementOf_of_ne_zero _ j _ (hr p)⟩,
        (hc ⟨fun p => 1 - ((p.1 : ℝ) : ℂ) / 2, by fun_prop⟩).subtype_mk _⟩
    have hH : ℓ.Homotopic (H.comp ⟨fun z => (1, z), by fun_prop⟩) := ⟨{
      toContinuousMap := H
      map_zero_left := fun z => Subtype.ext (by simp [H, hℓ z])
      map_one_left := fun _ => rfl }⟩
    refine KillsLoop.of_homotopic (KillsLoop.comp_map F (killsLoop_of_nullhomotopic _ ?_)) hH.symm
    have hn : ∀ p : unitInterval × Circle, ‖(((1 - (p.1 : ℝ)) / 2 : ℝ) : ℂ) * (p.2 : ℂ)‖ < 1 :=
      fun p => by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [p.1.2.2])]
        linarith [p.1.2.1]
    refine ⟨ν i (0, 0), ⟨{
      toFun := fun p => ν i (0, (((1 - (p.1 : ℝ)) / 2 : ℝ) : ℂ) * (p.2 : ℂ))
      continuous_toFun := (hF.2.2.2.2.1 i).continuousOn.comp_continuous (by fun_prop)
        fun p => ⟨mem_univ _, mem_ball_zero_iff.2 (hn p)⟩
      map_zero_left := fun z => ?_
      map_one_left := fun z => by simp }⟩⟩
    have h1 := hF.2.2.2.2.2.2.2.2.2 i (z : ℂ).arg 0 (1 / 2) ⟨by norm_num, by norm_num⟩
    have h2 : Complex.exp (((z : ℂ).arg : ℂ) * Complex.I) = z := by
      have h3 := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
      rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h3
    beta_reduce at h1
    rw [h2, hi] at h1
    show _ = f (T j ((z : ℂ).arg, 1 - (((1 : unitInterval) : ℝ) : ℂ) / 2))
    rw [hT j _ _ (by norm_num)]
    norm_num at h1 ⊢
    exact h1.symm

end Clasper

section Knot

/-- The solid tori of a clasper without disk-leaves miss the knot. -/
theorem apply_mem_complement {K : Knot.Link (𝓡 3) M 1} {C : GraphClasper o K.carrier} {U : Set M}
    {κ : Fin C.numEdges × Bool → ℝ × ℂ → M} (hd : C.numDiskLeaves = 0) (hκ : C.IsSurgeryTube U κ)
    (x : Fin C.numEdges × Bool) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) : κ x (t, w) ∈ K.complement :=
  (K.mem_complement _).2 fun i s h => disjoint_left.1 (disjoint_of_isSurgeryTube hd hκ)
    (hκ.apply_mem x t hw) (mem_iUnion.2 ⟨i, s, h⟩)

variable [T2Space N] {K : Knot.Link (𝓡 3) M 1} {K₁ : Knot.Link (𝓡 3) N 1}
  {C : GraphClasper o K.carrier} {U : Set M} {κ : Fin C.numEdges × Bool → ℝ × ℂ → M}
  [PathConnectedSpace K.complement]

/-- **Surgery at some edges of a connected null clasper** for a knot carries null-homologous loops
in the complement of the knot to null-homologous loops in the complement of the new knot. -/
theorem isNullLoop_of_isNullClasper (hC : IsConnected C.carrier) (hn : C.IsNullClasper K)
    (hκ : C.IsSurgeryTube U κ) {ι : Type*} {g : ι → Fin C.numEdges × Bool}
    {Z : Set (Fin C.numEdges)} (hg : ∀ y, y ∈ range g ↔ y.1 ∈ Z) {ν : ι → ℝ × ℂ → N}
    (hF : IsFramedSurgery o (fun i => κ (g i)) oN f ν) (hK₁ : ∀ t, K₁ 0 t = f (K 0 t))
    {ℓ : C(Circle, K.complement)} (hℓ : IsNullLoop ℓ)
    (hav : ∀ z, (ℓ z : M) ∉ GraphClasper.tubeCores κ) {ℓ' : C(Circle, K₁.complement)}
    (h' : ∀ z, (ℓ' z : N) = f (ℓ z)) : IsNullLoop ℓ' := by
  have hUK : U ⊆ K.complement := fun x hx => (K.mem_complement x).2 fun i t e =>
    disjoint_left.1 (disjoint_of_isSurgeryTube hn.1.1 hκ) hx (mem_iUnion.2 ⟨i, t, e⟩)
  have : Nonempty K₁.complement := ⟨ℓ' 1⟩
  have hR := isFramedSurgery_complement hF (fun i s t w hw e =>
    (K.mem_complement _).1 (apply_mem_complement hn.1.1 hκ (g i) s hw) 0 t e.symm) hK₁
  refine isNullLoop_of_isConnected
    (C := C.restrictOpens K.complement (hκ.exists_isAtlas_of_subset hUK)) ?_ hn.1.1 hn.2.1
    (hκ.restrictOpens hUK) (fun x c hc => ?_) hg hR hℓ (fun z hz => hav z ?_)
    fun z => Subtype.ext ?_
  · rw [GraphClasper.carrier_restrictOpens]
    rw [← image_preimage_eq_of_subset (f := (Subtype.val : K.complement → M)) (s := C.carrier)
      fun y hy => ⟨⟨y, hUK (hκ.carrier_subset_tube hy)⟩, rfl⟩] at hC
    exact ⟨hC.nonempty.of_image, Topology.IsInducing.subtypeVal.isPreconnected_image.1 hC.2⟩
  · refine (isNullClasper_iff_core hn.1 hn.2.1 hκ).1 hn x c fun z => ?_
    rw [hc z]
    exact coe_opensLift (apply_mem_complement hn.1.1 hκ x _ (by simp))
  · exact (Set.ext_iff.1 (tubeCores_opensLift fun x t =>
      apply_mem_complement hn.1.1 hκ x t (by simp)) (ℓ z)).1 hz
  · exact (h' z).trans (coe_opensLift (g := f ∘ Subtype.val)
      (show f (ℓ z) ∈ K₁.complement from h' z ▸ (ℓ' z).2)).symm

/-- **Null claspers stay null** after surgery on another connected null clasper away from them. -/
theorem isNullClasper_image (hC : IsConnected C.carrier) (hn : C.IsNullClasper K)
    (hκ : C.IsSurgeryTube U κ) {ν : Fin C.numEdges × Bool → ℝ × ℂ → N}
    (hF : IsFramedSurgery o κ oN f ν) (hK₁ : ∀ t, K₁ 0 t = f (K 0 t))
    {G : GraphClasper o K.carrier} (hG : G.IsNullClasper K) {V : Set M}
    {κG : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκG : G.IsSurgeryTube V κG)
    (hd : V ⊆ (GraphClasper.tubeCores κ)ᶜ) {G' : GraphClasper oN K₁.carrier}
    (ha : G'.IsAllowable) (hpos : 0 < G'.numNodes) {V' : Set N}
    {e : Fin G'.numEdges × Bool → Fin G.numEdges × Bool}
    (hG' : G'.IsSurgeryTube V' fun x => f ∘ κG (e x)) : G'.IsNullClasper K₁ := by
  refine (isNullClasper_iff_core ha hpos hG').2 fun x c hc => ?_
  let d : C(Circle, K.complement) :=
    ⟨fun z => ⟨_, apply_mem_complement hG.1.1 hκG (e x) (z : ℂ).arg (w := 0) (by simp)⟩,
      (continuous_tube hκG (e x) continuous_id continuous_const fun _ => by simp).subtype_mk _⟩
  exact isNullLoop_of_isNullClasper hC hn hκ (g := id) (Z := univ) (by simp) hF hK₁
    ((isNullClasper_iff_core hG.1 hG.2.1 hκG).1 hG (e x) d fun _ => rfl)
    (fun z => hd (hκG.apply_mem _ _ (by simp))) hc

/-- **The other edges of a null clasper.**  After surgery at some edges of a connected null clasper,
a clasper with the solid tori of other edges is null. -/
theorem isNullClasper_of_edges (hC : IsConnected C.carrier) (hn : C.IsNullClasper K)
    (hκ : C.IsSurgeryTube U κ) {ι : Type*} {g : ι → Fin C.numEdges × Bool}
    {Z : Set (Fin C.numEdges)} (hg : ∀ y, y ∈ range g ↔ y.1 ∈ Z) {ν : ι → ℝ × ℂ → N}
    (hF : IsFramedSurgery o (fun i => κ (g i)) oN f ν) (hK₁ : ∀ t, K₁ 0 t = f (K 0 t))
    {G : GraphClasper oN K₁.carrier} (ha : G.IsAllowable) (hpos : 0 < G.numNodes) {V : Set N}
    {θ : Fin G.numEdges × Bool → ℝ × ℂ → N} (hθ : G.IsSurgeryTube V θ)
    {e : Fin G.numEdges × Bool → Fin C.numEdges × Bool}
    (hf : ∀ x t (w : ℂ), ‖w‖ ≤ 1 → θ x (t, w) = f (κ (e x) (t, w))) : G.IsNullClasper K₁ := by
  refine (isNullClasper_iff_core ha hpos hθ).2 fun x c hc => ?_
  have hw : ∀ s : I, ‖((s : ℝ) : ℂ) / 2‖ ≤ 1 := fun s => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg s.2.1, Complex.norm_ofNat]
    linarith [s.2.2]
  -- the parallels of the cores
  let F : C(I × Circle, K.complement) :=
    ⟨fun p => ⟨_, apply_mem_complement hn.1.1 hκ (e x) (p.2 : ℂ).arg (hw p.1)⟩,
      (continuous_tube hκ (e x) continuous_snd (by fun_prop) fun p => hw p.1).subtype_mk _⟩
  let F₁ : C(I × Circle, K₁.complement) :=
    ⟨fun p => ⟨_, apply_mem_complement ha.1 hθ x (p.2 : ℂ).arg (hw p.1)⟩,
      (continuous_tube hθ x continuous_snd (by fun_prop) fun p => hw p.1).subtype_mk _⟩
  have h0 : IsNullLoop (F.comp ⟨fun z => (1, z), by fun_prop⟩) :=
    ((isNullClasper_iff_core hn.1 hn.2.1 hκ).1 hn (e x) (F.comp ⟨fun z => (0, z), by fun_prop⟩)
      fun z => by simp [F]).of_homotopic ⟨⟨F, fun _ => rfl, fun _ => rfl⟩⟩
  have h1 : IsNullLoop (F₁.comp ⟨fun z => (1, z), by fun_prop⟩) :=
    isNullLoop_of_isNullClasper hC hn hκ hg hF hK₁ h0 (fun z =>
      hκ.isFramedTubes.notMem_tubeCores (e x) _ (by simp) (hw 1)) fun z => hf x _ _ (hw 1)
  exact h1.of_homotopic (ContinuousMap.Homotopic.symm
    ⟨⟨F₁, fun z => Subtype.ext (by simp [F₁, hc]), fun _ => rfl⟩⟩)

end Knot

end FurtherNotions.NullClaspers

end
