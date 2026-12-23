/-
The Hodge bundle and the labels of the marked points.
-/
import Canon.Lemmas.GromovWitten.Hodge.ClassLaws
import Canon.Lemmas.GromovWitten.Hodge.TotalLimit
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ModuliMaps

/-!
# The Hodge bundle and the labels of the marked points

A stable curve with other labels of its marked points has the same normalisation and the same nodes,
so the same differentials.  Isomorphisms of curves, and maps by which curves converge, are such for
the relabelled curves.  So the total space of the Hodge bundle is mapped to itself over the map that
changes the labels.

## Main definitions

* `GromovWitten.relabelMarks`: the relabelled curve.
* `GromovWitten.relabelTotal`: the map of the total space.

## Main results

* `GromovWitten.relabelMap_mk`: the class of the relabelled curve.
* `GromovWitten.evenPullback_relabelMap_hodgeClass`: the Chern classes of the Hodge bundle do not
  depend on the labels.
-/

open Function Set Topology StableMappingClass.Moduli RiemannSurface
open scoped Manifold

noncomputable section

namespace GromovWitten

variable {g n : ℕ} (σ : Equiv.Perm (Fin n))

/-- The stable curve in which the mark with label `i` gets the label `σ i`. -/
@[reducible]
def relabelMarks (C : StableNodalCurve g n) : StableNodalCurve g n where
  carrier := C.carrier
  compactSpace := C.compactSpace
  nodes := C.nodes
  node := C.node
  mark := C.mark ∘ σ.symm
  injective_branch := C.injective_branch
  injective_mark := C.injective_mark.comp σ.symm.injective
  mark_ne_branch i := C.mark_ne_branch (σ.symm i)
  connected := C.connected
  genus_eq := C.genus_eq
  stable x hx := by
    rw [Nat.card_congr (σ.symm.subtypeEquiv fun i => Iff.rfl :
      {i // (C.mark ∘ σ.symm) i ∈ connectedComponent x} ≃ {i // C.mark i ∈ connectedComponent x})]
    exact C.stable x hx

variable {σ} (C : StableNodalCurve g n)

/-- The special points with the new labels. -/
theorem specialPoint_relabelMarks :
    specialPoint (relabelMarks σ C) = specialPoint C ∘ Sum.map id σ.symm := by
  funext s
  obtain p | j := s <;> rfl

/-- The relabelled curve is the gluing of the curve along nothing. -/
theorem isGluing_relabelMarks : (relabelMarks σ C).IsGluing (ι := Unit) (fun _ => C) ∅
    fun j => ⟨(), σ.symm j⟩ := by
  refine ⟨(isGluingPattern_relabel g σ).covers, fun _ => id, fun v => ⟨mdifferentiable_id, .id⟩,
    ⟨?_, fun x => ⟨⟨(), x⟩, rfl⟩⟩, ?_, fun _ => rfl⟩
  · rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ (rfl : x = y)
    rfl
  · rw [image_empty, union_empty, iUnion_const, Sym2.map_id, image_id]
    rfl

/-- The class of the relabelled curve. -/
theorem relabelMap_mk : relabelMap g σ (.mk C) = StableNodalCurve.Moduli.mk (relabelMarks σ C) :=
  relabelMap_eq (isGluing_relabelMarks C)

/-- The special points keep their places. -/
theorem special_relabelMarks : (relabelMarks σ C).branchSet ∪ range (relabelMarks σ C).mark =
    C.branchSet ∪ range C.mark :=
  congrArg (C.branchSet ∪ ·) (σ.symm.surjective.range_comp C.mark)

/-- The special points keep their places. -/
theorem range_specialPoint_relabelMarks :
    range (specialPoint (relabelMarks σ C)) = range (specialPoint C) := by
  rw [range_specialPoint, range_specialPoint, special_relabelMarks]

variable {C} {D : StableNodalCurve g n}

/-- An isomorphism of curves is one of the relabelled curves. -/
theorem _root_.StableMappingClass.Moduli.IsNodalIso.relabelMarks
    {e : Biholomorph C.carrier D.carrier} (h : IsNodalIso C D e) :
    IsNodalIso (relabelMarks σ C) (relabelMarks σ D) e :=
  ⟨h.1, fun _ => h.2 _⟩

/-- A marked disc is one of the relabelled curve. -/
theorem _root_.StableMappingClass.Moduli.IsMarkedDisc.relabelMarks {A N : Set C.carrier}
    {p : C.carrier} (h : IsMarkedDisc C A p N) : IsMarkedDisc (relabelMarks σ C) A p N := by
  rw [IsMarkedDisc, special_relabelMarks]
  exact h

/-- A neck is one of the relabelled curve. -/
theorem _root_.StableMappingClass.Moduli.IsNeck.relabelMarks {A B N : Set C.carrier}
    (h : IsNeck C A B N) : IsNeck (relabelMarks σ C) A B N := by
  rw [IsNeck, special_relabelMarks]
  refine h.imp_right ?_
  rintro ⟨p, q, P, Q, hpq, hPQ, hN, hP, hQ⟩
  exact ⟨p, q, P, Q, hpq, hPQ, hN, hP.relabelMarks, hQ.relabelMarks⟩

/-- The relabelled curves of converging curves converge by the same maps. -/
theorem IsNearLimit.relabelMarks {D : ℕ → StableNodalCurve g n} {h : ∀ k, C.carrier → (D k).carrier}
    (H : IsNearLimit C D h) :
    IsNearLimit (relabelMarks σ C) (fun k => relabelMarks σ (D k)) h := by
  obtain ⟨z, hz, hev⟩ := H
  let e := (Equiv.refl (Fin C.nodes × Bool)).sumCongr σ.symm
  refine ⟨z ∘ e, ⟨fun s => ?_, hz.2.comp_of_injective e.injective⟩,
    fun r hr ε hε => (hev r hr ε hε).mono fun k hk => ?_⟩
  · rw [specialPoint_relabelMarks]
    exact hz.1 _
  obtain ⟨U, neck, cap, hU, hKU, hh, hinj, hdil, hfree, hneck, hcap, hdisj, hcover⟩ := hk
  have hcore : core (z ∘ e) r = core z r :=
    Set.ext fun x => e.forall_congr_right (q := fun s => x ∉ (z s).symm '' Metric.ball 0 r)
  rw [IsNearlyWithinBy, hcore, special_relabelMarks]
  refine ⟨U, neck, cap ∘ σ.symm, hU, hKU, hh, hinj, hdil, hfree,
    fun k => ⟨(hneck k).1.relabelMarks, (hneck k).2⟩,
    fun i => ⟨(hcap _).1.relabelMarks, (hcap _).2⟩, ?_,
    (σ.symm.surjective.iUnion_comp cap).symm ▸ hcover⟩
  rw [← comp_id neck, ← Sum.elim_comp_map]
  exact hdisj.comp_of_injective (injective_id.sumMap σ.symm.injective)

variable (σ)

/-- The total space of the Hodge bundle over the map that changes the labels: the differentials are
the same. -/
def relabelTotal : C((hodgeBundle g n).Total, (hodgeBundle g n).Total) where
  toFun := Quotient.lift (fun x => .mk (C := relabelMarks σ x.1) x.2) fun _ _ ⟨e, he, h⟩ =>
    CurveBundle.Total.mk_eq_mk_iff.2 ⟨e, he.relabelMarks, h⟩
  continuous_toFun := continuous_of_isNearLimit fun H hθ => H.relabelMarks.tendsto_total_mk
    (by rwa [range_specialPoint_relabelMarks])

/-- The map lies over the map of the moduli spaces. -/
theorem proj_relabelTotal (x : (hodgeBundle g n).Total) :
    CurveBundle.Total.proj (relabelTotal σ x) = relabelMap g σ (CurveBundle.Total.proj x) := by
  obtain ⟨C, θ, rfl⟩ := CurveBundle.Total.exists_mk x
  exact (relabelMap_mk C).symm

/-- The map keeps the multiples. -/
theorem relabelTotal_smul (t : ℂ) (x : (hodgeBundle g n).Total) :
    relabelTotal σ (t • x) = t • relabelTotal σ x := by
  obtain ⟨C, θ, rfl⟩ := CurveBundle.Total.exists_mk x
  rfl

/-- Only zero vectors are mapped to zero vectors. -/
theorem mem_range_zeroSection_of_relabelTotal {x : (hodgeBundle g n).Total}
    (hx : relabelTotal σ x ∈ range (hodgeBundle g n).zeroSection) :
    x ∈ range (hodgeBundle g n).zeroSection := by
  obtain ⟨C, θ, rfl⟩ := CurveBundle.Total.exists_mk x
  exact CurveBundle.Total.mk_mem_range_zeroSection.2
    ((CurveBundle.Total.mk_mem_range_zeroSection (C := relabelMarks σ C)).1 hx)

/-- **The labels do not matter** for the Chern classes of the Hodge bundle. -/
theorem evenPullback_relabelMap_hodgeClass (hg : 2 < 2 * g + n) (j : ℕ) :
    evenPullback (relabelMap g σ) (hodgeClass g n j) = hodgeClass g n j := by
  refine evenPullback_hodgeClass (hg := hg) (hg₁ := hg) (k := 0) rfl ?_ j
  rw [pow_zero, mul_one]
  exact CurveBundle.map_eulerPolynomial _ _ hg hg (relabelTotal σ) (proj_relabelTotal σ)
    (relabelTotal_smul σ) (fun _ => mem_range_zeroSection_of_relabelTotal σ) rfl rfl

end GromovWitten
