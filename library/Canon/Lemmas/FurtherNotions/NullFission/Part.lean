/-
A part of a graph clasper which is closed under its edges is a graph clasper.
-/
import Canon.Lemmas.Clasper.AtlasConnected
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.YSurgery

/-!
# Parts of a clasper

A set of constituents of a clasper which contains with one end of an edge the other one is a
clasper, with the charts, the edges and the solid tori of the first one.

## Main results

* `FurtherNotions.NullFission.isAtlas_part`, `FurtherNotions.NullFission.exists_partClasper`
* `FurtherNotions.NullFission.exists_connected_part`: an allowable clasper with a node is a connected
  one and another one, with disjoint neighbourhoods.
-/

open Set Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.NullFission

section Index

variable {nl nd nn ne nl' nd' nn' ne' : ℕ} (il : Fin nl' → Fin nl) (id' : Fin nd' → Fin nd)
  (iv : Fin nn' → Fin nn)

/-- The constituents of a part. -/
def partConstituent : Fin nl' ⊕ Fin nd' ⊕ Fin nn' → Fin nl ⊕ Fin nd ⊕ Fin nn :=
  Sum.map il (Sum.map id' iv)

/-- The places of a part. -/
def partPlace : Fin nl' ⊕ Fin nd' ⊕ Fin nn' × Fin 3 → Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 :=
  Sum.map il (Sum.map id' (Prod.map iv id))

variable {il id' iv}

/-- The constituent at a place of a part. -/
theorem endConstituent_partPlace (x : Fin nl' ⊕ Fin nd' ⊕ Fin nn' × Fin 3) :
    endConstituent (partPlace il id' iv x) = partConstituent il id' iv (endConstituent x) := by
  rcases x with l | d | v <;> rfl

/-- The slot of a place of a part. -/
theorem endSlot_partPlace (x : Fin nl' ⊕ Fin nd' ⊕ Fin nn' × Fin 3) :
    endSlot (partPlace il id' iv x) = endSlot x := by
  rcases x with l | d | v <;> rfl

/-- The places at a constituent of a part are places of the part. -/
theorem exists_partPlace_eq {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3}
    {c : Fin nl' ⊕ Fin nd' ⊕ Fin nn'} (h : endConstituent x = partConstituent il id' iv c) :
    ∃ x', partPlace il id' iv x' = x ∧ endConstituent x' = c := by
  rcases c with l | d | v <;> rcases x with l₀ | d₀ | ⟨v₀, k⟩ <;>
    simp [endConstituent, partConstituent] at h
  · exact ⟨.inl l, by simp [partPlace, h], rfl⟩
  · exact ⟨.inr (.inl d), by simp [partPlace, h], rfl⟩
  · exact ⟨.inr (.inr (v, k)), by simp [partPlace, h], rfl⟩

/-- The constituents of a part are different. -/
theorem partConstituent_injective (hl : Function.Injective il) (hd : Function.Injective id')
    (hv : Function.Injective iv) : Function.Injective (partConstituent il id' iv) :=
  hl.sumMap (hd.sumMap hv)

/-- The places of a part are different. -/
theorem partPlace_injective (hl : Function.Injective il) (hd : Function.Injective id')
    (hv : Function.Injective iv) : Function.Injective (partPlace il id' iv) :=
  hl.sumMap (hd.sumMap (hv.prodMap Function.injective_id))

/-- The chart domain of a constituent of a part. -/
theorem chartDomain_partConstituent (c : Fin nl' ⊕ Fin nd' ⊕ Fin nn') :
    chartDomain (partConstituent il id' iv c) = chartDomain c := by
  rcases c with l | d | v <;> rfl

/-- The star of a constituent of a part is that of the constituent. -/
theorem stdStar_partConstituent (c : Fin nl' ⊕ Fin nd' ⊕ Fin nn') :
    stdStar (partConstituent il id' iv c) = stdStar c := by
  refine congrArg₂ (· ∪ ·) (by rcases c with l | d | v <;> rfl) (Subset.antisymm ?_ ?_)
  · refine iUnion_subset fun ⟨x, hx⟩ => ?_
    obtain ⟨x, rfl, hx'⟩ := exists_partPlace_eq hx
    rw [endSlot_partPlace]
    exact subset_iUnion_of_subset ⟨x, hx'⟩ subset_rfl
  · refine iUnion_subset fun ⟨x, hx⟩ => subset_iUnion_of_subset
      ⟨partPlace il id' iv x, (endConstituent_partPlace x).trans (congrArg _ hx)⟩ ?_
    rw [endSlot_partPlace]

/-- A set of constituents which contains with one end of an edge the other one is numbered, with its
edges. -/
theorem exists_partIndices (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (P : Fin nl ⊕ Fin nd ⊕ Fin nn → Prop)
    (hP : ∀ x y, (ends x).1 = (ends y).1 → P (endConstituent x) → P (endConstituent y)) :
    ∃ (nl' nd' nn' ne' : ℕ) (il : Fin nl' → Fin nl) (id' : Fin nd' → Fin nd) (iv : Fin nn' → Fin nn)
      (ie : Fin ne' → Fin ne) (ends' : Fin nl' ⊕ Fin nd' ⊕ Fin nn' × Fin 3 ≃ Fin ne' × Bool),
      Function.Injective il ∧ Function.Injective id' ∧ Function.Injective iv ∧
      Function.Injective ie ∧
      (∀ x, ends (partPlace il id' iv x) = (ie (ends' x).1, (ends' x).2)) ∧
      range (partConstituent il id' iv) = {c | P c} ∧
      range ie = {e | ∀ b, P (endConstituent (ends.symm (e, b)))} := by
  classical
  let L := Finite.equivFin {l // P (.inl l)}
  let D := Finite.equivFin {d // P (.inr (.inl d))}
  let V := Finite.equivFin {v // P (.inr (.inr v))}
  let X := Finite.equivFin {e // ∀ b, P (endConstituent (ends.symm (e, b)))}
  let il : Fin (Nat.card {l // P (.inl l)}) → Fin nl := fun i => (L.symm i).1
  let id' : Fin (Nat.card {d // P (.inr (.inl d))}) → Fin nd := fun i => (D.symm i).1
  let iv : Fin (Nat.card {v // P (.inr (.inr v))}) → Fin nn := fun i => (V.symm i).1
  have hl : Function.Injective il := Subtype.val_injective.comp L.symm.injective
  have hd : Function.Injective id' := Subtype.val_injective.comp D.symm.injective
  have hv : Function.Injective iv := Subtype.val_injective.comp V.symm.injective
  have hr : range (partConstituent il id' iv) = {c | P c} := by
    ext c
    constructor
    · rintro ⟨l | d | v, rfl⟩
      exacts [(L.symm l).2, (D.symm d).2, (V.symm v).2]
    · rcases c with l | d | v <;> intro h
      · exact ⟨.inl (L ⟨l, h⟩), congrArg Sum.inl (by simp [il])⟩
      · exact ⟨.inr (.inl (D ⟨d, h⟩)), congrArg (Sum.inr ∘ Sum.inl) (by simp [id'])⟩
      · exact ⟨.inr (.inr (V ⟨v, h⟩)), congrArg (Sum.inr ∘ Sum.inr) (by simp [iv])⟩
  have hx : ∀ x b, P (endConstituent (ends.symm ((ends (partPlace il id' iv x)).1, b))) :=
    fun x b => hP (partPlace il id' iv x) _ (by simp) (by
      rw [endConstituent_partPlace]
      exact hr.subset (mem_range_self _))
  let f : Fin (Nat.card {l // P (.inl l)}) ⊕ Fin (Nat.card {d // P (.inr (.inl d))}) ⊕
      Fin (Nat.card {v // P (.inr (.inr v))}) × Fin 3 →
        Fin (Nat.card {e // ∀ b, P (endConstituent (ends.symm (e, b)))}) × Bool := fun x =>
    (X ⟨_, hx x⟩, (ends (partPlace il id' iv x)).2)
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => partPlace_injective hl hd hv (ends.injective (Prod.ext
      (congrArg Subtype.val (X.injective (congrArg Prod.fst h))) (congrArg Prod.snd h :))),
      fun ⟨e, b⟩ => ?_⟩
    obtain ⟨c, hc⟩ : endConstituent (ends.symm ((X.symm e).1, b)) ∈
        range (partConstituent il id' iv) := hr ▸ (X.symm e).2 b
    obtain ⟨x, hx', -⟩ := exists_partPlace_eq hc.symm
    refine ⟨x, Prod.ext ?_ ?_⟩
    · exact X.eq_symm_apply.1 (Subtype.ext (by simp [hx']))
    · simp [f, hx']
  refine ⟨_, _, _, _, il, id', iv, fun e => (X.symm e).1, Equiv.ofBijective f hf, hl, hd, hv,
    Subtype.val_injective.comp X.symm.injective, fun x => ?_, hr, ?_⟩
  · simp [f]
  · ext e
    exact ⟨by rintro ⟨e, rfl⟩; exact (X.symm e).2, fun h => ⟨X ⟨e, h⟩, by simp⟩⟩

end Index

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {nl nd nn ne nl' nd' nn' ne' : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
  {il : Fin nl' → Fin nl} {id' : Fin nd' → Fin nd} {iv : Fin nn' → Fin nn} {ie : Fin ne' → Fin ne}
  {ends' : Fin nl' ⊕ Fin nd' ⊕ Fin nn' × Fin 3 ≃ Fin ne' × Bool}

/-- A part of a surface with an atlas, closed under its edges, has an atlas. -/
theorem isAtlas_part (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hl : Function.Injective il) (hd : Function.Injective id') (hv : Function.Injective iv)
    (he : Function.Injective ie)
    (hends : ∀ x, ends (partPlace il id' iv x) = (ie (ends' x).1, (ends' x).2)) :
    IsAtlas o γ (leaf ∘ il) (diskLeaf ∘ id') (node ∘ iv) (edge ∘ ie) ends' (twist ∘ ie)
      (χ ∘ partConstituent il id' iv) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hD := fun c => chartDomain_partConstituent (il := il) (id' := id') (iv := iv) c
  have hpi := partPlace_injective hl hd hv
  refine ⟨fun c => hD c ▸ h1 _, fun c p hp => h2 _ p (hD c ▸ hp), fun l => h3 _, fun d => h4 _,
    fun v => h5 _, fun x => ?_, fun c c' p p' hp hp' => ?_, fun l => h8 _, fun v => h9 _,
    fun d => h10 _⟩
  · have := h6 (partPlace il id' iv x)
    rw [hends, endConstituent_partPlace, endSlot_partPlace] at this
    exact this
  · refine (h7 _ _ p p' ((hD c).symm ▸ hp) ((hD c').symm ▸ hp')).trans (or_congr
      (and_congr_left' (partConstituent_injective hl hd hv).eq_iff) ⟨?_, ?_⟩)
    · rintro ⟨x, y, hxy, hxe, hx, hy, q, hq, e1, e2⟩
      obtain ⟨x, rfl, rfl⟩ := exists_partPlace_eq hx
      obtain ⟨y, rfl, rfl⟩ := exists_partPlace_eq hy
      simp only [hends, endSlot_partPlace] at hxe e1 e2
      exact ⟨x, y, fun h => hxy (congrArg _ h), he hxe, rfl, rfl, q, hq, e1, e2⟩
    · rintro ⟨x, y, hxy, hxe, rfl, rfl, q, hq, e1, e2⟩
      refine ⟨partPlace il id' iv x, partPlace il id' iv y, hpi.ne hxy, ?_,
        endConstituent_partPlace x, endConstituent_partPlace y, q, hq, ?_, ?_⟩
      · rw [hends, hends, hxe]
      · rwa [endSlot_partPlace]
      · rwa [endSlot_partPlace, hends]

/-- Constituents of a part which are reached in the surface are reached in the part. -/
theorem reflTransGen_isJoined_part
    (hends : ∀ x, ends (partPlace il id' iv x) = (ie (ends' x).1, (ends' x).2))
    {c₀ : Fin nl' ⊕ Fin nd' ⊕ Fin nn'} {c : Fin nl ⊕ Fin nd ⊕ Fin nn}
    (h : Relation.ReflTransGen (IsJoined ends) (partConstituent il id' iv c₀) c) :
    ∃ c', partConstituent il id' iv c' = c ∧ Relation.ReflTransGen (IsJoined ends') c₀ c' := by
  induction h with
  | refl => exact ⟨c₀, rfl, .refl⟩
  | tail _ hbc ih =>
    obtain ⟨b, rfl, hb⟩ := ih
    obtain ⟨x, y, hxy, hx, rfl⟩ := hbc
    obtain ⟨x, rfl, rfl⟩ := exists_partPlace_eq hx
    have hy : partPlace il id' iv (ends'.symm ((ends' x).1, (ends y).2)) = y := ends.injective (by
      rw [hends, ends'.apply_symm_apply]
      exact Prod.ext ((congrArg Prod.fst (hends x)).symm.trans hxy) rfl)
    exact ⟨_, (endConstituent_partPlace _).symm.trans (congrArg endConstituent hy),
      hb.tail ⟨x, _, by simp, rfl, rfl⟩⟩

/-- **A part of a clasper** which contains with one end of an edge the other one is a clasper, with
the solid tori at its edges. -/
theorem exists_partClasper {G : GraphClasper o γ}
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (P : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → Prop)
    (hP : ∀ x y, (ends x).1 = (ends y).1 → P (endConstituent x) → P (endConstituent y)) :
    ∃ (C : GraphClasper o γ) (ie : Fin C.numEdges → Fin G.numEdges),
      C.IsSurgeryTube (⋃ c ∈ {c | P c}, χ c '' chartDomain c) (fun z => κ (ie z.1, z.2)) ∧
      Function.Injective ie ∧ range ie = {e | ∀ b, P (endConstituent (ends.symm (e, b)))} ∧
      C.carrier = ⋃ c ∈ {c | P c}, χ c '' stdStar c ∧ (∀ l, ∃ l', C.leaf l = G.leaf l') ∧
      (G.numDiskLeaves = 0 → C.numDiskLeaves = 0) ∧
      C.numNodes = Nat.card {v // P (.inr (.inr v))} ∧
      (∀ v, P (.inr (.inr v)) → ∃ v', C.node v' = G.node v) ∧
      ∀ c₀, P c₀ → (∀ c, P c → Relation.ReflTransGen (IsJoined ends) c₀ c) →
        IsPreconnected C.carrier := by
  obtain ⟨nl', nd', nn', ne', il, id', iv, ie, ends', hl, hd, hv, he, hends, hr, hre⟩ :=
    exists_partIndices ends P hP
  have hA := isAtlas_part h hl hd hv he hends
  have hrv : range iv = {v | P (.inr (.inr v))} := by
    ext v
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨v, rfl⟩
      exact hr.subset ⟨.inr (.inr v), rfl⟩
    · obtain ⟨l | d | v', h'⟩ := hr.superset h
      · cases h'
      · cases h'
      · exact ⟨v', Sum.inr_injective (Sum.inr_injective h')⟩
  refine ⟨{ numLeaves := nl', numDiskLeaves := nd', numNodes := nn', numEdges := ne'
            leaf := _, diskLeaf := _, node := _, edge := _, exists_atlas' := ⟨_, _, _, hA⟩ },
    ie, ⟨ends', _, _, hA, ?_, fun x t w hw => ?_⟩, he, hre, ?_, fun l => ⟨il l, rfl⟩, fun h0 => ?_,
    (Nat.card_fin nn').symm.trans (Nat.card_congr ((Equiv.ofInjective iv hv).trans
      (Equiv.setCongr hrv))), fun v h => (hrv.superset h).imp fun _ e => congrArg G.node e,
    fun c₀ h₀ hc => ?_⟩
  · rw [← hr, biUnion_range]
    exact iUnion_congr fun c => by
      rw [chartDomain_partConstituent]
      rfl
  · have := hκ (partPlace il id' iv x) t w hw
    rw [hends, endConstituent_partPlace, endSlot_partPlace] at this
    exact this
  · refine hA.iUnion_image_stdStar.symm.trans ?_
    rw [← hr, biUnion_range]
    exact iUnion_congr fun c => by
      rw [stdStar_partConstituent]
      rfl
  · exact Nat.eq_zero_of_not_pos fun h => (id' ⟨0, h⟩).pos.ne' h0
  · obtain ⟨c₀, rfl⟩ := hr.superset h₀
    refine hA.isPreconnected_carrier c₀ fun c => ?_
    obtain ⟨c', h', hc'⟩ := reflTransGen_isJoined_part hends
      (hc (partConstituent il id' iv c) (hr.subset (mem_range_self c)))
    exact partConstituent_injective hl hd hv h' ▸ hc'

/-- **An allowable clasper with a node is a connected one and the rest**, which is allowable: they
have disjoint neighbourhoods, and their solid tori are those of the clasper. -/
theorem exists_connected_part {G : GraphClasper o γ} (hG : G.IsAllowable) (hn : 0 < G.numNodes)
    {U : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκ : G.IsSurgeryTube U κ) :
    ∃ (C₁ C₂ : GraphClasper o γ) (U₁ U₂ : Set M)
      (e : (Fin C₁.numEdges × Bool) ⊕ (Fin C₂.numEdges × Bool) ≃ Fin G.numEdges × Bool),
      C₁.numNodes + C₂.numNodes = G.numNodes ∧ IsConnected C₁.carrier ∧
      C₁.IsAllowable ∧ C₂.IsAllowable ∧
      (∀ l, ∃ l', C₁.leaf l = G.leaf l') ∧ (∀ l, ∃ l', C₂.leaf l = G.leaf l') ∧
      C₁.IsSurgeryTube U₁ (fun z => κ (e (.inl z))) ∧
      C₂.IsSurgeryTube U₂ (fun z => κ (e (.inr z))) ∧ Disjoint U₁ U₂ ∧ U₁ ∪ U₂ = U := by
  obtain ⟨ends, twist, χ, hχ, rfl, hχκ⟩ := hκ
  let c₀ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes := .inr (.inr ⟨0, hn⟩)
  let P := Relation.ReflTransGen (IsJoined ends) c₀
  have hP : ∀ x y, (ends x).1 = (ends y).1 → P (endConstituent x) → P (endConstituent y) :=
    fun x y hxy h => h.tail ⟨x, y, hxy, rfl, rfl⟩
  obtain ⟨C₁, ie₁, hT₁, hi₁, he₁, hC₁, hl₁, hd₁, hn₁, hv₁, hc₁⟩ := exists_partClasper hχ hχκ P hP
  obtain ⟨C₂, ie₂, hT₂, hi₂, he₂, hC₂, hl₂, hd₂, hn₂, hv₂, -⟩ :=
    exists_partClasper hχ hχκ (fun c => ¬P c) fun x y hxy h h' => h (hP y x hxy.symm h')
  have hU : Disjoint (⋃ c ∈ {c | P c}, χ c '' chartDomain c)
      (⋃ c ∈ {c | ¬P c}, χ c '' chartDomain c) := by
    refine disjoint_left.2 fun z h₁ h₂ => ?_
    obtain ⟨c, hc, p, hp, rfl⟩ := mem_iUnion₂.1 h₁
    obtain ⟨c', hc', p', hp', e⟩ := mem_iUnion₂.1 h₂
    rcases (hχ.2.2.2.2.2.2.1 c' c p' p hp' hp).1 e with ⟨rfl, -⟩ | ⟨x, y, -, h, rfl, rfl, -⟩
    · exact hc' hc
    · exact hc' (hP y x h.symm hc)
  have hunion : ∀ s : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → Set M,
      (⋃ c ∈ {c | P c}, s c) ∪ (⋃ c ∈ {c | ¬P c}, s c) = ⋃ c, s c := fun s => by
    rw [← biUnion_union, show {c | P c} ∪ {c | ¬P c} = univ from union_compl_self _, biUnion_univ]
  have hG' : C₁.carrier ∪ C₂.carrier = G.carrier := by
    rw [hC₁, hC₂, hunion, hχ.iUnion_image_stdStar]
    rfl
  obtain ⟨v₀, hv₀⟩ := hv₁ ⟨0, hn⟩ .refl
  have hcc : IsConnected C₁.carrier := ⟨(C₁.node_nonempty v₀).mono (C₁.node_subset_carrier v₀),
    hc₁ c₀ .refl fun c hc => hc⟩
  let f : (Fin C₁.numEdges × Bool) ⊕ (Fin C₂.numEdges × Bool) → Fin G.numEdges × Bool :=
    Sum.elim (Prod.map ie₁ id) (Prod.map ie₂ id)
  have hf : Function.Bijective f := by
    refine ⟨(hi₁.prodMap Function.injective_id).sumElim (hi₂.prodMap Function.injective_id)
      fun a b h => ?_, fun ⟨e, b⟩ => ?_⟩
    · have h₁ := he₁.subset (mem_range_self a.1) false
      rw [show ie₁ a.1 = ie₂ b.1 from congrArg Prod.fst h] at h₁
      exact he₂.subset (mem_range_self b.1) false h₁
    · by_cases h : P (endConstituent (ends.symm (e, false)))
      · obtain ⟨a, rfl⟩ := he₁.superset fun b => hP _ (ends.symm (e, b)) (by simp) h
        exact ⟨.inl (a, b), rfl⟩
      · obtain ⟨a, rfl⟩ := he₂.superset fun b h' =>
          h (hP (ends.symm (e, b)) _ (by simp) h')
        exact ⟨.inr (a, b), rfl⟩
  refine ⟨C₁, C₂, _, _, Equiv.ofBijective f hf, ?_, hcc,
    (GraphClasper.isAllowable_iff_of_isConnected hcc).2 ⟨hd₁ hG.1, v₀.pos⟩,
    ⟨hd₂ hG.1, fun x hx => ?_⟩, hl₁, hl₂, hT₁, hT₂, hU, hunion _⟩
  · classical
    rw [hn₁, hn₂, ← Nat.card_sum, Nat.card_congr (Equiv.sumCompl _), Nat.card_fin]
  obtain ⟨i, hi⟩ := hG.2 x (hG' ▸ .inr hx)
  have hsub : connectedComponentIn G.carrier x ⊆ C₂.carrier := by
    have h₂ := isPreconnected_connectedComponentIn.subset_right_of_subset_union hT₁.isOpen
      hT₂.isOpen hU ((connectedComponentIn_subset G.carrier x).trans (hG'.symm.subset.trans
        (union_subset_union hT₁.carrier_subset_tube hT₂.carrier_subset_tube)))
      ⟨x, mem_connectedComponentIn (hG' ▸ .inr hx), hT₂.carrier_subset_tube hx⟩
    exact fun y hy => (hG'.symm.subset (connectedComponentIn_subset _ _ hy)).resolve_left fun h =>
      disjoint_left.1 hU (hT₁.carrier_subset_tube h) (h₂ hy)
  have hPi : ¬P (.inr (.inr i)) := fun h => by
    obtain ⟨j, hj⟩ := hv₁ i h
    obtain ⟨y, hy⟩ := C₁.node_nonempty j
    exact disjoint_left.1 hU (hT₁.carrier_subset_tube (C₁.node_subset_carrier j hy))
      (hT₂.carrier_subset_tube (hsub (hi (hj ▸ hy))))
  obtain ⟨j, hj⟩ := hv₂ i hPi
  exact ⟨j, hj ▸ hi.trans (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (hG' ▸ .inr hx)) hsub)⟩

end FurtherNotions.NullFission

end
