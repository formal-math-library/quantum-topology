/-
Foams of one shape with upright bindings have one colour matrix.
-/
import Canon.Lemmas.FloerLinks.FlatMap.UprightBindings
import Canon.Lemmas.FloerLinks.TraceEvaluation
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleEnds
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamPairs

/-!
# Colour matrices of foams of one shape

Two foams with upright bindings and homeomorphic point sets have corresponding colourings, with
surfaces of the same Euler characteristics.  Their circles are the lines over the vertices at
which the colouring of the lower web parts the two pigments.  So without decorations they have
one colour matrix.

## Main definitions

* `FloerLinks.FlatMap.SameShape.colouringEquiv`: the bijection of colourings.

## Main results

* `FloerLinks.FlatMap.SameShape.eulerChar_filter`: surfaces keep their Euler characteristic.
* `FloerLinks.FlatMap.SameShape.colourMatrix_eq`: **one colour matrix**.
-/

open GlFoam GlFoam.Triangulation FoamCat Set Filter Topology

namespace FloerLinks.FlatMap

open Trace

variable {Γ Γ' : PlaneWeb} {W W' : FoamBetween Γ Γ'} {f g : Trace.Space → Trace.Space} {N : ℕ}

/-- Where a thick segment meets two thin ones a colouring gives it their pigments. -/
theorem colouring_union {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ)
    {p : ℝ × ℝ} {a b c : Fin Γ.numEdges} (hA : Γ.segmentsThrough p = {a, b, c})
    (hdir : (Γ.tail a = p ∧ Γ.head b = p ∧ Γ.head c = p) ∨
      (Γ.head a = p ∧ Γ.tail b = p ∧ Γ.tail c = p)) : γ b ∪ γ c = γ a := by
  classical
  have hne := Γ.tail_ne_head
  have only : ∀ x, Γ.tail x = p ∨ Γ.head x = p → x = a ∨ x = b ∨ x = c := fun x hx => by
    simpa [hA] using PlaneWeb.mem_segmentsThrough.2 hx
  ext i
  rw [Finset.mem_union]
  rcases hdir with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨x, hx, hxi⟩ := (hγ.2.2.2 p i).1
        (h.elim (fun h => ⟨b, hb, h⟩) fun h => ⟨c, hc, h⟩)
      rcases only x (Or.inl hx) with rfl | rfl | rfl
      exacts [hxi, absurd (hx.trans hb.symm) (hne _), absurd (hx.trans hc.symm) (hne _)]
    · obtain ⟨x, hx, hxi⟩ := (hγ.2.2.2 p i).2 ⟨a, ha, h⟩
      rcases only x (Or.inr hx) with rfl | rfl | rfl
      exacts [absurd (ha.trans hx.symm) (hne _), Or.inl hxi, Or.inr hxi]
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨x, hx, hxi⟩ := (hγ.2.2.2 p i).2
        (h.elim (fun h => ⟨b, hb, h⟩) fun h => ⟨c, hc, h⟩)
      rcases only x (Or.inr hx) with rfl | rfl | rfl
      exacts [hxi, absurd (hb.trans hx.symm) (hne _), absurd (hc.trans hx.symm) (hne _)]
    · obtain ⟨x, hx, hxi⟩ := (hγ.2.2.2 p i).1 ⟨a, ha, h⟩
      rcases only x (Or.inl hx) with rfl | rfl | rfl
      exacts [absurd (hx.trans ha.symm) (hne _), Or.inl hxi, Or.inr hxi]

namespace HasUprightBindings

/-- The pigments along a binding are those of the segments at its vertex. -/
theorem coloursAlong_eq (H : HasUprightBindings W) (c : Colouring N W.toFoam) {s : W.toFoam.Side}
    (hs : IsBinding W.vertex s) :
    {S | ∃ x ∈ sidesAlong W.vertex s, c.pigments x.1 = S} =
      Γ.coloursAt (W.bottomPigments c) (tail W.vertex s).1 := by
  have key := H.facetsAlong_eq hs
  ext S
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hm : W.toFoam.facet x.1 ∈ facetsAlong W s := ⟨x, hx, rfl⟩
    rw [key] at hm
    obtain ⟨e, he, h⟩ := hm
    exact ⟨e, PlaneWeb.mem_segmentsThrough.1 he, congrArg c.1 h⟩
  · rintro ⟨e, he, rfl⟩
    have hm : W.toFoam.facet (W.bottomSide e).1 ∈ facetsAt W (tail W.vertex s).1 :=
      ⟨e, PlaneWeb.mem_segmentsThrough.2 he, rfl⟩
    rw [← key] at hm
    obtain ⟨x, hx, h⟩ := hm
    exact ⟨x, hx, congrArg c.1 h⟩

/-- A set of pigments by facets that are consistent at the vertices of the lower web flows at
every binding. -/
theorem union_of_isColouring (H : HasUprightBindings W) {c : Facet W.vertex → Finset (Fin N)}
    (hγ : Γ.IsColouring fun e => c (W.toFoam.facet (W.bottomSide e).1)) {s : W.toFoam.Side}
    (hs : IsThick W.vertex W.prev s) :
    c (W.toFoam.facet (W.prev s).1) ∪ c (W.toFoam.facet (W.prev (W.prev s)).1) =
      c (W.toFoam.facet s.1) := by
  classical
  obtain ⟨a, b, d, hA, -, -, -, hdir, hth⟩ :=
    PlaneWeb.exists_split ((isVertex_iff _).1 (H.upright s hs.1).2)
  have key := H.facetsAlong_eq hs.1
  set F := fun e => W.toFoam.facet (W.bottomSide e).1 with hF
  have hat : facetsAt W (tail W.vertex s).1 = {F a, F b, F d} := by
    ext G
    simp [facetsAt, hA, hF, eq_comm]
  have hall := (Foam.sidesAlong_of_binding hs.1).2.2.2
  have halong : facetsAlong W s = {W.toFoam.facet s.1, W.toFoam.facet (W.prev s).1,
      W.toFoam.facet (W.prev (W.prev s)).1} := by
    ext G
    simp [facetsAlong, hall, eq_comm]
  rw [halong, hat] at key
  have th : ∀ e, W.thickness (F e) = Γ.thickness e := fun e => (W.bottomSide_spec e).2.2
  have hflow : W.thickness (W.toFoam.facet s.1) = W.thickness (W.toFoam.facet (W.prev s).1) +
      W.thickness (W.toFoam.facet (W.prev (W.prev s)).1) := W.flow s hs
  have hp₁ := W.thickness_pos (W.toFoam.facet (W.prev s).1)
  have hp₂ := W.thickness_pos (W.toFoam.facet (W.prev (W.prev s)).1)
  have hpb := Γ.thickness_pos b
  have hpd := Γ.thickness_pos d
  set f₀ := W.toFoam.facet s.1
  set f₁ := W.toFoam.facet (W.prev s).1
  set f₂ := W.toFoam.facet (W.prev (W.prev s)).1
  have hsub : ∀ G ∈ ({f₀, f₁, f₂} : Set (Facet W.vertex)), G = F a ∨ G = F b ∨ G = F d :=
    fun G hG => by rw [key] at hG; simpa using hG
  have hsup : ∀ G ∈ ({F a, F b, F d} : Set (Facet W.vertex)), G = f₀ ∨ G = f₁ ∨ G = f₂ :=
    fun G hG => by rw [← key] at hG; simpa using hG
  have hle : W.thickness (F a) ≤ W.thickness f₀ := by
    rcases hsup (F a) (by simp) with e | e | e <;> rw [e] <;> omega
  have h0 : f₀ = F a := by
    rcases hsub f₀ (by simp) with e | e | e
    · exact e
    all_goals rw [e, th, th, hth] at hle; omega
  have hu := colouring_union hγ hA hdir
  have thin₁ : ∀ G, G = f₁ ∨ G = f₂ → G = F b ∨ G = F d := fun G hG => by
    rcases hsub G (by rcases hG with rfl | rfl <;> simp) with e | e
    · exfalso
      rw [← h0] at e
      rcases hG with rfl | rfl <;> rw [← e] at hflow <;> omega
    · exact e
  have thin₂ : ∀ G, G = F b ∨ G = F d → G = f₁ ∨ G = f₂ := fun G hG => by
    rcases hsup G (by rcases hG with rfl | rfl <;> simp) with e | e
    · exfalso
      rw [h0] at e
      rcases hG with rfl | rfl <;>
        (have e' := congrArg W.thickness e; rw [th, th, hth] at e'; omega)
    · exact e
  rw [h0]
  ext i
  rw [← hu, Finset.mem_union, Finset.mem_union]
  constructor
  · rintro (h | h)
    · rcases thin₁ f₁ (Or.inl rfl) with e | e <;> rw [e] at h
      exacts [Or.inl h, Or.inr h]
    · rcases thin₁ f₂ (Or.inr rfl) with e | e <;> rw [e] at h
      exacts [Or.inl h, Or.inr h]
  · rintro (h | h)
    · rcases thin₂ (F b) (Or.inl rfl) with e | e
      exacts [Or.inl (e ▸ h), Or.inr (e ▸ h)]
    · rcases thin₂ (F d) (Or.inr rfl) with e | e
      exacts [Or.inl (e ▸ h), Or.inr (e ▸ h)]

/-- The circle of a pair runs along a binding exactly where the segments below part the pair. -/
theorem exists_circleSide_iff_parted (H : HasUprightBindings W) (c : Colouring N W.toFoam)
    {i j : Fin N} {s : W.toFoam.Side} (hs : IsBinding W.vertex s) :
    (∃ t, c.IsCircleSide i j t ∧ edge W.vertex t = edge W.vertex s) ↔
      Parted (Γ.coloursAt (W.bottomPigments c) (tail W.vertex s).1) i j := by
  rw [c.exists_circleSide_iff, H.coloursAlong_eq c hs]

/-- The arcs of a pair: the edges of its circle sides. -/
def circleArc (c : Colouring N W.toFoam) (i j : Fin N) (a b : Trace.Space) : Prop :=
  ∃ u, c.IsCircleSide i j u ∧ tail W.vertex u = a ∧ head W.vertex u = b

/-- The circle sides run along their edges. -/
theorem hasArcs_circleArc (c : Colouring N W.toFoam) (i j : Fin N) :
    SlabFoam.HasArcs (W := W.toSlab) c i j (circleArc c i j) :=
  ⟨fun u hu => ⟨_, _, ⟨u, hu, rfl, rfl⟩, rfl⟩,
    fun _ _ ⟨u, hu, ha, hb⟩ => ⟨u, hu, by rw [edge, ha, hb]⟩⟩

variable {c : Colouring N W.toFoam} {i j : Fin N}

/-- An arc stands over a vertex at which the pigments part. -/
theorem of_circleArc (H : HasUprightBindings W) {a b : Trace.Space} (h : circleArc c i j a b) :
    a.1 = b.1 ∧ a.2 ∈ Icc (0 : ℝ) 1 ∧ b.2 ∈ Icc (0 : ℝ) 1 ∧ Γ.IsVertex a.1 ∧
      Parted (Γ.coloursAt (W.bottomPigments c) a.1) i j := by
  obtain ⟨u, hu, rfl, rfl⟩ := h
  obtain ⟨h₁, h₂⟩ := H.upright u hu.1.1
  exact ⟨h₁.symm, W.mem_slab _ (Finset.mem_image.2 ⟨(u.1, u.2), Finset.mem_univ _, rfl⟩),
    W.mem_slab _ (Finset.mem_image.2 ⟨(u.1, u.2 + 1), Finset.mem_univ _, rfl⟩), h₂,
    (H.exists_circleSide_iff_parted c hu.1.1).1 ⟨u, hu, rfl⟩⟩

/-- **The line over a vertex that parts the pigments is one circle.** -/
theorem eqvGen_column (H : HasUprightBindings W) {p : ℝ × ℝ} (hp : Γ.IsVertex p)
    (hP : Parted (Γ.coloursAt (W.bottomPigments c) p) i j) {a b : Trace.Space}
    (hab : circleArc c i j a b) (ha : a.1 = p) :
    Relation.EqvGen (circleArc c i j) a (p, 0) ∧
      Relation.EqvGen (circleArc c i j) (p, 0) (p, 1) := by
  classical
  have h := IsSpatial.of_isEmbedded W.embedded
  set pt : ℝ → Trace.Space := fun z => (p, z) with hpt
  -- the line is covered by circle sides
  have hclosed : IsClosed (⋃ u ∈ {u | c.IsCircleSide i j u},
      segment ℝ (tail W.vertex u) (head W.vertex u)) :=
    (Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_segment_space _ _
  have hcover : ∀ z ∈ Icc (0 : ℝ) 1, ∃ u, c.IsCircleSide i j u ∧
      pt z ∈ segment ℝ (tail W.vertex u) (head W.vertex u) := by
    have hfin : (pt ⁻¹' (points W.vertex : Set Trace.Space)).Finite :=
      (points W.vertex).finite_toSet.preimage
        (fun z _ z' _ e => congrArg Prod.snd e : InjOn pt _)
    have key : Ioo (0 : ℝ) 1 ∩ (pt ⁻¹' (points W.vertex : Set Trace.Space))ᶜ ⊆
        pt ⁻¹' ⋃ u ∈ {u | c.IsCircleSide i j u},
          segment ℝ (tail W.vertex u) (head W.vertex u) := by
      rintro z ⟨hz, hzP⟩
      obtain ⟨s, θ, hθ, he, hs, -⟩ := H.column p hp z hz hzP
      have hps : (tail W.vertex s).1 = p := by
        have := congrArg Prod.fst he
        simpa [(H.upright s hs).1] using this
      obtain ⟨u, hu, hue⟩ := (H.exists_circleSide_iff_parted c hs).2 (hps ▸ hP)
      refine mem_iUnion₂.2 ⟨u, hu, ?_⟩
      have hm := param_mem_segment (p := tail W.vertex s) (q := head W.vertex s) hθ
      rw [he] at hm
      rcases Sym2.eq_iff.1 hue with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
      exacts [hm, segment_symm ℝ (tail W.vertex s) _ ▸ hm]
    intro z hz
    have hmem := (hclosed.preimage (show Continuous pt by fun_prop)).closure_subset_iff.2 key
      (show z ∈ closure (Ioo (0 : ℝ) 1 ∩ (pt ⁻¹' (points W.vertex : Set Trace.Space))ᶜ) from
        closure_mono ((hfin.countable.dense_compl ℝ).open_subset_closure_inter isOpen_Ioo)
          |>.trans_eq closure_closure <| by rwa [closure_Ioo (zero_ne_one (α := ℝ))])
    simpa using hmem
  -- so it lies on one circle
  obtain ⟨u₀, hu₀, hm₀⟩ := hcover 0 ⟨le_rfl, zero_le_one⟩
  have hone : ∀ u, c.IsCircleSide i j u → ∀ z ∈ Icc (0 : ℝ) 1,
      pt z ∈ segment ℝ (tail W.vertex u) (head W.vertex u) →
        circleOf c i j u = circleOf c i j u₀ := by
    intro u hu z hz hzu
    let A : Set ℝ := pt ⁻¹' circlePoints c i j (circleOf c i j u₀)
    let B : Set ℝ := pt ⁻¹' ⋃ v ∈ {v | c.IsCircleSide i j v ∧ circleOf c i j v ≠ circleOf c i j u₀},
      segment ℝ (tail W.vertex v) (head W.vertex v)
    by_contra hne
    have hA : IsClosed A := (isClosed_circlePoints c i j _).preimage (by fun_prop)
    have hB : IsClosed B := ((Set.toFinite _).isClosed_biUnion fun _ _ =>
      isClosed_segment_space _ _).preimage (by fun_prop)
    obtain ⟨w, -, hwA, hwB⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc A B hA hB
      (fun w hw => by
        obtain ⟨v, hv, hwv⟩ := hcover w hw
        by_cases e : circleOf c i j v = circleOf c i j u₀
        · exact Or.inl ((mem_circlePoints ..).2 ⟨v, ⟨hv, e⟩, hwv⟩)
        · exact Or.inr (mem_iUnion₂.2 ⟨v, ⟨hv, e⟩, hwv⟩))
      ⟨0, ⟨le_rfl, zero_le_one⟩, (mem_circlePoints ..).2 ⟨u₀, ⟨hu₀, rfl⟩, hm₀⟩⟩
      ⟨z, hz, mem_iUnion₂.2 ⟨u, ⟨hu, hne⟩, hzu⟩⟩
    obtain ⟨v, ⟨hv, hvc⟩, hwv⟩ := (mem_circlePoints ..).1 hwA
    obtain ⟨v', ⟨hv', hvc'⟩, hwv'⟩ := mem_iUnion₂.1 hwB
    exact hvc' ((circleOf_eq_of_mem c i j h hv' hv hwv' hwv).trans hvc)
  -- its ends are ends of sides
  have hend : ∀ z, z = 0 ∨ z = 1 → ∀ u, c.IsCircleSide i j u →
      pt z ∈ segment ℝ (tail W.vertex u) (head W.vertex u) →
        (c.circleGraph i j).Reachable (pt z) (tail W.vertex u) := by
    intro z hz u hu hzu
    rw [segment_eq_image'] at hzu
    obtain ⟨θ, hθ, he⟩ := hzu
    simp only at he
    rcases hθ.1.eq_or_lt with rfl | h0
    · simp only [zero_smul, add_zero] at he
      rw [← he]
    rcases hθ.2.eq_or_lt with rfl | h1
    · rw [← he, one_smul, add_sub_cancel]
      exact (c.circleGraph_adj hu).reachable.symm
    have := (H.of_isBindingPoint ⟨u, θ, ⟨h0, h1⟩, he, hu.1.1⟩).2
    rcases hz with rfl | rfl <;> simp [pt] at this
  have gen : ∀ {v w : Trace.Space}, (c.circleGraph i j).Reachable v w →
      Relation.EqvGen (circleArc c i j) v w := by
    rintro v w ⟨q⟩
    induction q with
    | nil => exact .refl _
    | cons hadj _ ih =>
      obtain ⟨⟨u, hu, he⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hadj
      refine (?_ : Relation.EqvGen _ _ _).trans _ _ _ ih
      rcases Sym2.eq_iff.1 he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      exacts [.rel _ _ ⟨u, hu, e₁, e₂⟩, (Relation.EqvGen.rel _ _ ⟨u, hu, e₁, e₂⟩).symm _ _]
  obtain ⟨u, hu, rfl, -⟩ := hab
  have hz₀ := hend 0 (Or.inl rfl) u₀ hu₀ hm₀
  obtain ⟨u₁, hu₁, hm₁⟩ := hcover 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨gen ((SimpleGraph.ConnectedComponent.eq.1 ?_).trans hz₀.symm),
    gen ((hz₀.trans (SimpleGraph.ConnectedComponent.eq.1
      (hone u₁ hu₁ 1 ⟨zero_le_one, le_rfl⟩ hm₁).symm)).trans (hend 1 (Or.inr rfl) u₁ hu₁ hm₁).symm)⟩
  have ht : pt (tail W.vertex u).2 = tail W.vertex u := Prod.ext ha.symm rfl
  exact hone u hu _ (W.mem_slab _ (Finset.mem_image.2 ⟨(u.1, u.2), Finset.mem_univ _, rfl⟩))
    (ht.symm ▸ left_mem_segment ℝ _ _)

/-- The paths of arcs join only the two ends of the lines over parting vertices. -/
theorem of_eqvGen (H : HasUprightBindings W) {v w : Trace.Space}
    (h : Relation.EqvGen (circleArc c i j) v w) : v = w ∨ (v.1 = w.1 ∧ v.2 ∈ Icc (0 : ℝ) 1 ∧
      w.2 ∈ Icc (0 : ℝ) 1 ∧ ∃ a b, circleArc c i j a b ∧ a.1 = v.1) := by
  induction h with
  | rel a b hab =>
    obtain ⟨h₁, h₂, h₃, -⟩ := H.of_circleArc hab
    exact Or.inr ⟨h₁, h₂, h₃, a, b, hab, rfl⟩
  | refl a => exact Or.inl rfl
  | symm a b _ ih =>
    rcases ih with rfl | ⟨h₁, h₂, h₃, x, y, hxy, hx⟩
    exacts [Or.inl rfl, Or.inr ⟨h₁.symm, h₃, h₂, x, y, hxy, hx.trans h₁⟩]
  | trans a b d _ _ ih ih' =>
    rcases ih with rfl | ⟨h₁, h₂, h₃, x, y, hxy, hx⟩
    · exact ih'
    rcases ih' with rfl | ⟨h₁', -, h₃', -⟩
    exacts [Or.inr ⟨h₁, h₂, h₃, x, y, hxy, hx⟩,
      Or.inr ⟨h₁.trans h₁', h₂, h₃', x, y, hxy, hx⟩]

/-- Where the lines part alike, paths join the ends alike. -/
theorem eqvGen_of_parted (H : HasUprightBindings W) (H' : HasUprightBindings W')
    {c' : Colouring N W'.toFoam} (hb : W'.bottomPigments c' = W.bottomPigments c)
    {v w : Trace.Space} (hv : SlabFoam.IsOutside v) (hw : SlabFoam.IsOutside w)
    (h : Relation.EqvGen (circleArc c i j) v w) : Relation.EqvGen (circleArc c' i j) v w := by
  rcases H.of_eqvGen h with rfl | ⟨h₁, h₂, h₃, a, b, hab, ha⟩
  · exact .refl _
  obtain ⟨-, -, -, hvert, hP⟩ := H.of_circleArc hab
  rw [ha] at hvert hP
  obtain ⟨s, θ, hθ, z, he, hs⟩ : ∃ s, ∃ θ ∈ Ioo (0 : ℝ) 1,
      ∃ z, tail W'.vertex s + θ • (head W'.vertex s - tail W'.vertex s) = (v.1, z) ∧
        IsBinding W'.vertex s := by
    obtain ⟨z, hz, hzP⟩ := ((Ioo_infinite (zero_lt_one (α := ℝ))).sdiff
      ((points W'.vertex).finite_toSet.preimage (f := fun z => (v.1, z))
        fun z _ z' _ e => congrArg Prod.snd e)).nonempty
    obtain ⟨s, θ, hθ, he, hs, -⟩ := H'.column v.1 hvert z hz hzP
    exact ⟨s, θ, hθ, z, he, hs⟩
  have hps : (tail W'.vertex s).1 = v.1 := by
    have := congrArg Prod.fst he
    simpa [(H'.upright s hs).1] using this
  rw [← hb] at hP
  obtain ⟨u, hu, hue⟩ := (H'.exists_circleSide_iff_parted c' hs).2 (hps ▸ hP)
  have hupr := (H'.upright u hu.1.1).1
  have hu1 : (tail W'.vertex u).1 = v.1 := by
    rcases Sym2.eq_iff.1 hue with ⟨e₁, -⟩ | ⟨e₁, e₂⟩
    · rw [e₁, hps]
    · rw [← hupr, e₂, hps]
  have line := (H'.eqvGen_column hvert hP ⟨u, hu, rfl, rfl⟩ hu1).2
  have end' : ∀ x : Trace.Space, x.1 = v.1 → x.2 ∈ Icc (0 : ℝ) 1 → SlabFoam.IsOutside x →
      Relation.EqvGen (circleArc c' i j) x (v.1, 0) := fun x hx hxI hxo => by
    rcases hxo with h0 | h1
    · rw [show x = (v.1, (0 : ℝ)) from Prod.ext hx (le_antisymm h0 hxI.1)]
      exact .refl _
    · rw [show x = (v.1, (1 : ℝ)) from Prod.ext hx (le_antisymm hxI.2 h1)]
      exact line.symm _ _
  exact (end' v rfl h₂ hv).trans _ _ _ ((end' w h₁.symm h₃ hw).symm _ _)

end HasUprightBindings

namespace SameShape

variable (h : SameShape W W' f g)
include h

/-- The colouring of the second foam with the pigments of partner facets. -/
noncomputable def mapColouring (c : Colouring N W.toFoam) : Colouring N W'.toFoam :=
  ⟨fun F => c.1 (h.facetEquiv.symm F), fun F => by
    rw [c.2.1, ← h.thickness_facetEquiv, Equiv.apply_symm_apply], fun _ hs => by
    refine h.right.union_of_isColouring (c := fun F => c.1 (h.facetEquiv.symm F)) ?_ hs
    convert W.toSlab.isColouring_bottomPigments c using 1
    funext e
    rw [← h.facetEquiv_bottomSide, Equiv.symm_apply_apply]
    rfl⟩

/-- **Colourings correspond.** -/
noncomputable def colouringEquiv : Colouring N W.toFoam ≃ Colouring N W'.toFoam where
  toFun := h.mapColouring
  invFun := h.symm.mapColouring
  left_inv c := Subtype.ext (funext fun F => congrArg c.1 (h.facetEquiv.symm_apply_apply F))
  right_inv c := Subtype.ext (funext fun F => congrArg c.1 (h.facetEquiv.apply_symm_apply F))

/-- The inverse bijection is that of the inverse homeomorphism. -/
theorem colouringEquiv_symm : (h.colouringEquiv (N := N)).symm = h.symm.colouringEquiv :=
  Equiv.ext fun _ => rfl

/-- Partner facets carry the same pigments. -/
theorem colouringEquiv_apply (c : Colouring N W.toFoam) (F : Facet W.vertex) :
    (h.colouringEquiv c).1 (h.facetEquiv F) = c.1 F :=
  congrArg c.1 (h.facetEquiv.symm_apply_apply F)

/-- The lower web is coloured alike. -/
theorem bottomPigments_colouringEquiv (c : Colouring N W.toFoam) :
    W'.bottomPigments (h.colouringEquiv c) = W.bottomPigments c := funext fun e =>
  (congrArg (h.colouringEquiv c).1 (h.facetEquiv_bottomSide e)).symm.trans
    (h.colouringEquiv_apply c _)

/-- Surfaces go into those of partner colourings. -/
theorem mapsTo_surface (c : Colouring N W.toFoam) (p : Finset (Fin N) → Prop) [DecidablePred p] :
    MapsTo f (⋃ t ∈ Finset.univ.filter fun t => p (c.pigments t), convexHull ℝ (range (W.vertex t)))
      (⋃ t ∈ Finset.univ.filter fun t => p ((h.colouringEquiv c).pigments t),
        convexHull ℝ (range (W'.vertex t))) := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
  have hC : IsClosed (foamSupport W ∩ f ⁻¹'
      ⋃ t ∈ Finset.univ.filter fun t => p ((h.colouringEquiv c).pigments t),
        convexHull ℝ (range (W'.vertex t))) :=
    h.rel.continuousOn.preimage_isClosed_of_isClosed (isClosed_foamSupport W)
      (isClosed_biUnion_finset fun t _ => isClosed_hull t)
  refine (hull_subset_of_inner_subset (IsSpatial.of_isEmbedded W.embedded) t hC
    (exceptional W W' g) (fun y hy he => ?_) hxt).2
  have hg := h.isGood_of_inner hy he
  obtain ⟨t', ht'⟩ := mem_iUnion.1 (h.rel.mapsTo hg.mem)
  refine ⟨hg.mem, mem_iUnion₂.2 ⟨t', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ht'⟩⟩
  show p ((h.colouringEquiv c).1 (W'.toFoam.facet t'))
  rw [← h.facetEquiv_facet hg (inner_subset_hull t hy) ht', h.colouringEquiv_apply]
  exact (Finset.mem_filter.1 ht).2

/-- **Surfaces keep their Euler characteristic.** -/
theorem eulerChar_filter (c : Colouring N W.toFoam) (p : Finset (Fin N) → Prop) [DecidablePred p] :
    eulerChar W'.vertex (Finset.univ.filter fun t => p ((h.colouringEquiv c).pigments t)) =
      eulerChar W.vertex (Finset.univ.filter fun t => p (c.pigments t)) := by
  classical
  obtain ⟨K, hK, hs, hc⟩ := exists_complex (IsSpatial.of_isEmbedded W.embedded)
    (Finset.univ.filter fun t => p (c.pigments t))
  obtain ⟨K', hK', hs', hc'⟩ := exists_complex (IsSpatial.of_isEmbedded W'.embedded)
    (Finset.univ.filter fun t => p ((h.colouringEquiv c).pigments t))
  obtain ⟨-, -, e⟩ := K.exists_isHomologyFinite_and_eulerCharacteristic_space hK
  obtain ⟨-, -, e'⟩ := K'.exists_isHomologyFinite_and_eulerCharacteristic_space hK'
  have hto : MapsTo f K.space K'.space := by rw [hs, hs']; exact h.mapsTo_surface c p
  have hback : MapsTo g K'.space K.space := by
    rw [hs, hs']
    have := h.symm.mapsTo_surface (h.colouringEquiv c) p
    rwa [← h.colouringEquiv_symm, Equiv.symm_apply_apply] at this
  have hsub : K.space ⊆ foamSupport W := by
    rw [hs]; exact iUnion₂_subset fun t _ => subset_iUnion_of_subset t subset_rfl
  have hsub' : K'.space ⊆ foamSupport W' := by
    rw [hs']; exact iUnion₂_subset fun t _ => subset_iUnion_of_subset t subset_rfl
  let φ : K.space ≃ₜ K'.space :=
    { toFun := hto.restrict
      invFun := hback.restrict
      left_inv := fun x => Subtype.ext (h.rel.leftInvOn (hsub x.2))
      right_inv := fun x => Subtype.ext (h.rel.rightInvOn (hsub' x.2))
      continuous_toFun := (h.rel.continuousOn.mono hsub).mapsToRestrict hto
      continuous_invFun := (h.rel.continuousOn'.mono hsub').mapsToRestrict hback }
  rw [← hc, ← hc', ← e, ← e']
  exact (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph φ).symm

/-- **One colour matrix.**  Undecorated foams of one shape with upright bindings have the same
colour matrix. -/
theorem colourMatrix_eq (hW : IsUndecorated W) (hW' : IsUndecorated W') :
    SlabFoam.colourMatrix N W.toSlab = SlabFoam.colourMatrix N W'.toSlab := by
  classical
  have num : ∀ {V : FoamBetween Γ Γ'}, IsUndecorated V → ∀ c : Colouring N V.toFoam,
      V.toSlab.numerator c = 1 := fun {V} hV c => Finset.prod_eq_one fun F _ => by
    show MvPolynomial.rename _ (V.decoration F).1 = 1
    rw [hV F]
    exact map_one _
  refine SlabFoam.colourMatrix_eq_of_pairing h.colouringEquiv
    (fun c => h.bottomPigments_colouringEquiv c)
    (fun c => funext fun e => (congrArg (h.colouringEquiv c).1 (h.facetEquiv_topSide e)).symm.trans
      (h.colouringEquiv_apply c _))
    (fun c => (num hW' _).trans (num hW c).symm)
    (fun c i => h.eulerChar_filter c fun P => i ∈ P)
    (fun c i j => h.eulerChar_filter c fun P => ¬ (i ∈ P ↔ j ∈ P))
    (fun c i j => HasUprightBindings.circleArc c i j)
    (fun c i j => HasUprightBindings.circleArc (h.colouringEquiv c) i j)
    (fun c i j => HasUprightBindings.hasArcs_circleArc c i j)
    (fun c i j => HasUprightBindings.hasArcs_circleArc _ i j) fun c i j => ?_
  have uniq : ∀ {V : FoamBetween Γ Γ'}, HasUprightBindings V → ∀ {d : Colouring N V.toFoam}
      (a b a' b' v : Trace.Space), HasUprightBindings.circleArc d i j a b →
      HasUprightBindings.circleArc d i j a' b' → SlabFoam.IsOutside v → (v = a ∨ v = b) →
      (v = a' ∨ v = b') → a = a' ∧ b = b' := by
    intro V hV d a b a' b' v hab hab' hv hm hm'
    obtain ⟨-, h₂, h₃, -⟩ := hV.of_circleArc hab
    have hz : v.2 = 0 ∨ v.2 = 1 := by
      have hI : v.2 ∈ Icc (0 : ℝ) 1 := by rcases hm with rfl | rfl <;> assumption
      exact hv.imp (fun e => le_antisymm e hI.1) fun e => le_antisymm hI.2 e
    obtain ⟨u, hu, rfl, rfl⟩ := hab
    obtain ⟨u', hu', rfl, rfl⟩ := hab'
    obtain rfl := V.toSlab.circleSide_eq_of_plane (c := d) hu hu' hz (Sym2.mem_iff.2 hm)
      (Sym2.mem_iff.2 hm')
    exact ⟨rfl, rfl⟩
  have exit : ∀ {V : FoamBetween Γ Γ'}, HasUprightBindings V → ∀ {d : Colouring N V.toFoam}
      (a b : Trace.Space), HasUprightBindings.circleArc d i j a b →
      ∃ w, SlabFoam.IsOutside w ∧ Relation.EqvGen (HasUprightBindings.circleArc d i j) a w := by
    intro V hV d a b hab
    obtain ⟨-, -, -, hvert, hP⟩ := hV.of_circleArc hab
    exact ⟨(a.1, 0), Or.inl le_rfl, (hV.eqvGen_column hvert hP hab rfl).1⟩
  exact ⟨uniq h.left, uniq h.right, exit h.left, exit h.right, fun v w hv hw =>
    ⟨h.left.eqvGen_of_parted h.right (h.bottomPigments_colouringEquiv c) hv hw,
      h.right.eqvGen_of_parted h.left (h.bottomPigments_colouringEquiv c).symm hv hw⟩⟩

end SameShape

end FloerLinks.FlatMap
