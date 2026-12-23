/-
Twin surfaces over closed curves have one Euler characteristic.
-/
import Canon.Lemmas.FloerLinks.Locality.ThinWebs

/-!
# Twin surfaces over closed curves

Where the segments of a condition form closed curves in two coloured webs that are one inside a
disc, those leaving the disc have one Euler value in both, since each of these sets of curves is
made of the inner segments and the leaving ones and the two meet at ends of inner segments only.
So in two contexts twin surfaces have the same Euler characteristic.

## Main results

* `FloerLinks.Interchange.exists_eulerValue_wallSurface`: the common value of the strips.
* `FloerLinks.Interchange.eulerChar_eq_of_closed`: **one Euler characteristic**.
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat Set
open FloerLinks.OneLine FloerLinks.Locality

namespace FloerLinks.Interchange

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' Δ Δ' : PlaneWeb} {U : Set (ℝ × ℝ)}

/-- A segment that leaves the disc meets one inside at an end of an inner segment. -/
theorem isEnd_of_meet (hU : Convex ℝ U) (hΓ : IsArcEnd U Γ) {e f : Fin Γ.numEdges}
    (he : Γ.tail e ∉ U ∨ Γ.head e ∉ U) (hf : Γ.tail f ∈ U ∧ Γ.head f ∈ U) {p : ℝ × ℝ}
    (hpe : p ∈ segment ℝ (Γ.tail e) (Γ.head e)) (hpf : p ∈ segment ℝ (Γ.tail f) (Γ.head f)) :
    p ∈ U ∧ IsEnd U Γ p := by
  classical
  have hpU : p ∈ U := hU.segment_subset hf.1 hf.2 hpf
  have hne : e ≠ f := fun h => by subst h; exact he.elim (· hf.1) (· hf.2)
  obtain ⟨h₁, h₂⟩ := Γ.meet e f hne ⟨hpe, hpf⟩
  have hm₁ : e ∈ Γ.segmentsThrough p :=
    PlaneWeb.mem_segmentsThrough.2 (h₁.imp Eq.symm fun h => Eq.symm h)
  have hm₂ : f ∈ Γ.segmentsThrough p :=
    PlaneWeb.mem_segmentsThrough.2 (h₂.imp Eq.symm fun h => Eq.symm h)
  have hdeg := Γ.degree p (h₁.imp (fun h => ⟨e, h.symm⟩) fun h => ⟨e, Eq.symm h⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg
  have h2 := hdeg.resolve_right (hΓ.not_isVertex p hpU (hΓ.notMem_interior he hpe))
  have hA : Γ.segmentsThrough p = {e, f} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.2 ⟨hm₁, Finset.singleton_subset_iff.2 hm₂⟩)
    (by rw [Finset.card_pair hne]; exact h2.le)).symm
  refine ⟨hpU, f, ?_⟩
  have hno : ¬ (Γ.tail e ∈ U ∧ Γ.head e ∈ U) := fun h => he.elim (· h.1) (· h.2)
  ext x
  simp only [innerAt, hA, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hx⟩
    exacts [absurd hx hno, rfl]
  · rintro rfl
    exact ⟨Or.inr rfl, hf⟩

open Classical in
/-- **The strips over the leaving parts of closed curves** have one value in two webs that are one
inside the disc. -/
theorem exists_eulerValue_wallSurface (hU : Convex ℝ U) (hΓ : IsArcEnd U Γ) (hΔ : IsArcEnd U Δ)
    {γ : Fin Γ.numEdges → Finset (Fin N)} {δ : Fin Δ.numEdges → Finset (Fin N)}
    (hγ : Γ.IsColouring γ) (hδ : Δ.IsColouring δ)
    (hinner : innerSegments U Γ = innerSegments U Δ) (hcol : SameInnerColours U γ δ)
    {P : Finset (Fin N) → Prop} (h₀ : Γ.eulerOf (Finset.univ.filter fun e => P (γ e)) = 0)
    (h₁ : Δ.eulerOf (Finset.univ.filter fun e => P (δ e)) = 0) :
    ∃ m, HasEulerValue (wallSurface U Γ γ P) m ∧ HasEulerValue (wallSurface U Δ δ P) m := by
  have strips : ∀ (A : PlaneWeb) (α : Fin A.numEdges → Finset (Fin N)), wallSurface U A α P =
      (⋃ e ∈ Finset.univ.filter fun e => (A.tail e ∉ U ∨ A.head e ∉ U) ∧ P (α e),
        segment ℝ (A.tail e) (A.head e)) ×ˢ Icc (0 : ℝ) 1 := fun A α => by
    ext x
    simp only [wallSurface, Set.mem_ofPred_eq, mem_prod, mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop, and_assoc]
    exact and_comm
  obtain ⟨a, ha⟩ : ∃ a, HasEulerValue (wallSurface U Γ γ P) a :=
    ⟨_, strips Γ γ ▸ (hasEulerValue_segments Γ _).prod_Icc zero_le_one⟩
  obtain ⟨b, hb⟩ : ∃ b, HasEulerValue (wallSurface U Δ δ P) b :=
    ⟨_, strips Δ δ ▸ (hasEulerValue_segments Δ _).prod_Icc zero_le_one⟩
  refine ⟨a, ha, ?_⟩
  have hcol' : SameInnerColours U δ γ :=
    fun f f' ht hh et eh => (hcol f' f (et ▸ ht) (eh ▸ hh) et.symm eh.symm).symm
  let full (A : PlaneWeb) (α : Fin A.numEdges → Finset (Fin N)) : Set ((ℝ × ℝ) × ℝ) :=
    (⋃ e ∈ Finset.univ.filter fun e => P (α e), segment ℝ (A.tail e) (A.head e)) ×ˢ Icc (0 : ℝ) 1
  let ins (A : PlaneWeb) (α : Fin A.numEdges → Finset (Fin N)) (x : (ℝ × ℝ) × ℝ) : Prop :=
    x.2 ∈ Icc (0 : ℝ) 1 ∧ ∃ f, (A.tail f ∈ U ∧ A.head f ∈ U) ∧ P (α f) ∧
      x.1 ∈ segment ℝ (A.tail f) (A.head f)
  have hfull : ∀ {A α x}, x ∈ full A α ↔ ins A α x ∨ x ∈ wallSurface U A α P := fun {A α x} => by
    simp only [full, ins, wallSurface, Set.mem_ofPred_eq, mem_prod, mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨⟨e, hP, hx⟩, hz⟩
      by_cases he : A.tail e ∈ U ∧ A.head e ∈ U
      exacts [Or.inl ⟨hz, e, he, hP, hx⟩, Or.inr ⟨hz, e, not_and_or.1 he, hP, hx⟩]
    · rintro (⟨hz, e, -, hP, hx⟩ | ⟨hz, e, -, hP, hx⟩) <;> exact ⟨⟨e, hP, hx⟩, hz⟩
  have move : ∀ {A B : PlaneWeb} {α : Fin A.numEdges → Finset (Fin N)}
      {β : Fin B.numEdges → Finset (Fin N)}, IsArcEnd U A → IsArcEnd U B → A.IsColouring α →
      B.IsColouring β → innerSegments U A = innerSegments U B → SameInnerColours U α β →
      ∀ x, ins A α x → ins B β x ∧ (x ∈ wallSurface U A α P → x ∈ wallSurface U B β P) := by
    rintro A B α β hA hB hα hβ hin hc x ⟨hz, f, hf, hP, hx⟩
    obtain ⟨f', ht', hh', heq⟩ := hin.subset
      (⟨f, hf.1, hf.2, rfl⟩ : (A.tail f, A.head f, A.thickness f) ∈ innerSegments U A)
    simp only [Prod.mk.injEq] at heq
    refine ⟨⟨hz, f', ⟨ht', hh'⟩, hc f f' hf.1 hf.2 heq.1.symm heq.2.1.symm ▸ hP,
      heq.1 ▸ heq.2.1 ▸ hx⟩, fun hw => ?_⟩
    obtain ⟨-, e, he, -, hxe⟩ := id hw
    obtain ⟨hxU, hend⟩ := isEnd_of_meet hU hA he hf hxe hx
    exact mem_wallSurface_of_isEnd hA hB hα hβ hin hc hw hxU hend
  have key := HasEulerValue.add_eq_add hasUniqueWeights_space
    ((hasEulerValue_segments Γ _).prod_Icc zero_le_one : HasEulerValue (full Γ γ) _) hb
    ((hasEulerValue_segments Δ _).prod_Icc zero_le_one : HasEulerValue (full Δ δ) _) ha fun x => by
    by_cases hx : ins Γ γ x
    · obtain ⟨hx', hw⟩ := move hΓ hΔ hγ hδ hinner hcol x hx
      have hw' := (move hΔ hΓ hδ hγ hinner.symm hcol' x hx').2
      rw [if_pos (hfull.2 (Or.inl hx)), if_pos (hfull.2 (Or.inl hx'))]
      by_cases h : x ∈ wallSurface U Γ γ P
      · rw [if_pos h, if_pos (hw h)]
      · rw [if_neg h, if_neg (mt hw' h)]
    · have hx' : ¬ ins Δ δ x := fun h => hx (move hΔ hΓ hδ hγ hinner.symm hcol' x h).1
      have eΓ : x ∈ full Γ γ ↔ x ∈ wallSurface U Γ γ P := hfull.trans (or_iff_right hx)
      have eΔ : x ∈ full Δ δ ↔ x ∈ wallSurface U Δ δ P := hfull.trans (or_iff_right hx')
      by_cases h : x ∈ wallSurface U Γ γ P <;> by_cases h' : x ∈ wallSurface U Δ δ P
      · rw [if_pos (eΓ.2 h), if_pos h', if_pos (eΔ.2 h'), if_pos h]
      · rw [if_pos (eΓ.2 h), if_neg h', if_neg (mt eΔ.1 h'), if_pos h, add_comm]
      · rw [if_neg (mt eΓ.1 h), if_pos h', if_pos (eΔ.2 h'), if_neg h, add_comm]
      · rw [if_neg (mt eΓ.1 h), if_neg h', if_neg (mt eΔ.1 h'), if_neg h]
  rw [h₀, h₁, zero_add, zero_add] at key
  exact key ▸ hb

open Classical in
/-- **Twin surfaces over closed curves have one Euler characteristic.** -/
theorem eulerChar_eq_of_closed {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {δ : Fin Δ.numEdges → Finset (Fin N)}
    {δ' : Fin Δ'.numEdges → Finset (Fin N)} (C : IsContext U γ γ' δ δ')
    {T : LocalTerm N} {W : FoamBetween Γ Γ'} {V : FoamBetween Δ Δ'}
    (hW : T.IsRealizedBy U W) (hV : T.IsRealizedBy U V) {y : Colouring N W.toFoam}
    {y' : Colouring N V.toFoam} (hb : W.bottomPigments y = γ) (hb' : V.bottomPigments y' = δ)
    (htw : IsTwinColouring U y y') {P : Finset (Fin N) → Prop}
    (h₀ : Γ.eulerOf (Finset.univ.filter fun e => P (γ e)) = 0)
    (h₁ : Δ.eulerOf (Finset.univ.filter fun e => P (δ e)) = 0) :
    eulerChar V.vertex (Finset.univ.filter fun t => P (y'.pigments t)) =
      eulerChar W.vertex (Finset.univ.filter fun t => P (y.pigments t)) := by
  obtain ⟨m, hm, hm'⟩ := exists_eulerValue_wallSurface C.strict.convex C.arcs C.arcs'
    C.fillable.isColouring C.fillable'.isColouring C.inner C.colours h₀ h₁
  have := C.eulerChar_add_eq P hW hV hb hb' htw hm hm'
  omega

end FloerLinks.Interchange
