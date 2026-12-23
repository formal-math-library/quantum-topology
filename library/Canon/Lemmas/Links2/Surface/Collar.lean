/-
Collars of the unit circle of the plane and of a meridian of the torus.
-/
import Canon.Lemmas.Surface.TorusSeparation
import Canon.Lemmas.BordismPresentation.Generation.Handle.TubeIsotopy

/-!
# Collars of two curves

The unit circle of the plane has a collar, given by polar coordinates.  The meridian `p.2 = 1` of
the torus `Circle × Circle` has one too, and its complement, an open annulus, is cut into two
half-open annuli by a parallel circle.

## Main results

* `Published2.Collar.exists_collar_unitCircle`: the collar of the unit circle.
* `Published2.Collar.union_arcs`, `Published2.Collar.disjoint_arcs`: the two parts of the torus.
* `Published2.Collar.exists_collar_meridian`: the collar of the meridian.
-/

open Set Topology Real

namespace Published2.Collar

/-- The unit circle has the punctured plane as a collar. -/
theorem exists_collar_unitCircle : ∃ f : Circle × ℝ → ℂ, IsOpenEmbedding f ∧
    f '' {p | p.2 = 0} = Metric.sphere 0 1 ∧ f '' {p | 0 < p.2} = {z | 1 < ‖z‖} ∧
    f '' {p | p.2 < 0} ⊆ Metric.ball 0 1 := by
  set f : Circle × ℝ → ℂ := fun p => BordismPresentation.Handle.polarHomeomorph p with hf
  have hn : ∀ p, ‖f p‖ = Real.exp p.2 := BordismPresentation.Handle.norm_polarHomeomorph
  have hr : ∀ z : ℂ, z ≠ 0 → ∃ p, f p = z := fun z hz => by
    obtain ⟨p, hp⟩ := BordismPresentation.Handle.polarHomeomorph.surjective ⟨z, hz⟩
    exact ⟨p, congrArg Subtype.val hp⟩
  refine ⟨f, isOpen_ne.isOpenEmbedding_subtypeVal.comp
    BordismPresentation.Handle.polarHomeomorph.isOpenEmbedding, ?_, ?_, ?_⟩
  · ext z
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [hn, show p.2 = 0 from hp, Real.exp_zero]
    · intro hz
      obtain ⟨p, rfl⟩ := hr z (norm_ne_zero_iff.1 (hz ▸ one_ne_zero))
      exact ⟨p, (Real.exp_eq_one_iff _).1 ((hn p).symm.trans hz), rfl⟩
  · ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (Real.one_lt_exp_iff.2 hp).trans_eq (hn p).symm
    · intro hz
      obtain ⟨p, rfl⟩ := hr z (norm_pos_iff.1 (one_pos.trans hz))
      exact ⟨p, Real.one_lt_exp_iff.1 (hz.trans_eq (hn p)), rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_ball_zero_iff, hn]
    exact Real.exp_lt_one_iff.2 hp

/-- The points of the torus whose second coordinate has its angle in `A`. -/
def arc (A : Set ℝ) : Set (Circle × Circle) := univ ×ˢ (Circle.exp '' A)

theorem isConnected_arc {A : Set ℝ} (hA : IsConnected A) : IsConnected (arc A) :=
  isConnected_univ.prod (hA.image _ Circle.exp.continuous.continuousOn)

theorem isOpen_arc {A : Set ℝ} (hA : IsOpen A) : IsOpen (arc A) :=
  isOpen_univ.prod (isLocalHomeomorph_circleExp.isOpenMap _ hA)

/-- The angles of a full turn give the complement of the meridian. -/
theorem arc_Ioo : arc (Ioo 0 (2 * π)) = {p | p.2 = 1}ᶜ := by
  ext ⟨a, u⟩
  simp only [arc, mem_prod, mem_univ, true_and, mem_compl_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, rfl⟩ h
    exact ht.2.ne (Circle.exp_injOn_Ioc (by simp) ⟨ht.1, ht.2.le⟩
      (right_mem_Ioc.2 two_pi_pos) (h.trans Circle.exp_two_pi.symm))
  · intro hu
    obtain ⟨t, ht, rfl⟩ : u ∈ Circle.exp '' Ioc 0 (0 + 2 * π) :=
      (Circle.periodic_exp.image_Ioc two_pi_pos 0).symm ▸ Circle.exp_surjective u
    rw [zero_add] at ht
    exact ⟨t, ⟨ht.1, ht.2.lt_of_ne fun h => hu (h ▸ Circle.exp_two_pi)⟩, rfl⟩

theorem union_arcs {A B : Set ℝ} (h : A ∪ B = Ioo 0 (2 * π)) :
    arc A ∪ arc B = {p | p.2 = 1}ᶜ := by
  rw [← arc_Ioo, ← h, arc, arc, arc, image_union, prod_union]

theorem disjoint_arcs {A B : Set ℝ} (h : A ∪ B = Ioo 0 (2 * π)) (hd : Disjoint A B) :
    Disjoint (arc A) (arc B) := by
  refine Set.disjoint_left.2 ?_
  rintro ⟨a, _⟩ ⟨-, s, hs, rfl⟩ ⟨-, t, ht, hst⟩
  have hi := (Circle.exp_injOn_Ioc (a := 0) (b := 2 * π) (by simp)).mono Ioo_subset_Ioc_self
  exact Set.disjoint_left.1 hd hs (hi (h ▸ Or.inr ht) (h ▸ Or.inl hs) hst ▸ ht)

/-- The meridian has a collar with its upper half in the first quarter turn and its lower half in
the last. -/
theorem exists_collar_meridian : ∃ f : Circle × ℝ → Circle × Circle, IsOpenEmbedding f ∧
    f '' {p | p.2 = 0} = {p | p.2 = 1} ∧ f '' {p | 0 < p.2} ⊆ arc (Ioo 0 (π / 2)) ∧
    f '' {p | p.2 < 0} ⊆ arc (Ioo (3 * π / 2) (2 * π)) := by
  have ho : IsOpenEmbedding arctan :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp tanOrderIso.symm.toHomeomorph.isOpenEmbedding
  have hm : ∀ t, arctan t ∈ Ioc (-π) π := fun t =>
    ⟨by linarith [neg_pi_div_two_lt_arctan t, pi_pos], by linarith [arctan_lt_pi_div_two t, pi_pos]⟩
  have he : IsOpenEmbedding fun t : ℝ => Circle.exp (arctan t) :=
    .of_continuous_injective_isOpenMap (by fun_prop)
      (fun s t h => arctan_injective (Circle.exp_injOn_Ioc (by linarith) (hm s) (hm t) h))
      (isLocalHomeomorph_circleExp.isOpenMap.comp ho.isOpenMap)
  refine ⟨Prod.map id fun t : ℝ => Circle.exp (arctan t), .prodMap .id he, ?_, ?_, ?_⟩
  · ext ⟨a, u⟩
    constructor
    · rintro ⟨⟨b, t⟩, ht, h⟩
      obtain rfl : t = 0 := ht
      exact (congrArg Prod.snd h).symm.trans (by simp)
    · intro hu
      exact ⟨(a, 0), rfl, Prod.ext rfl ((by simp : Circle.exp (arctan 0) = 1).trans hu.symm)⟩
  · rintro _ ⟨⟨b, t⟩, ht, rfl⟩
    exact ⟨trivial, arctan t, ⟨arctan_pos.2 ht, arctan_lt_pi_div_two t⟩, rfl⟩
  · rintro _ ⟨⟨b, t⟩, ht, rfl⟩
    exact ⟨trivial, arctan t + 2 * π, ⟨by linarith [neg_pi_div_two_lt_arctan t],
      by linarith [arctan_lt_zero.2 ht]⟩, Circle.periodic_exp _⟩

end Published2.Collar
