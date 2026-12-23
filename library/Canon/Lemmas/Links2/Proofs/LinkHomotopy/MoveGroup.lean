/-
The group of moves of the classes of string links.
-/
import Canon.Lemmas.LinkHomotopy.Decide.MoveBridge
import Canon.Lemmas.LinkHomotopy.Markov.Change
import Canon.Published2.StringLinkClass

/-!
# The group of moves

For points on a circle the proofs write the conjugations and the partial conjugations along the
radial arcs as permutations of the group of classes of configurations.  Officially the group of
moves consists of permutations of the classes of string links, and its partial conjugations are
along any given arcs.  The isomorphism of the two groups of classes carries one group of moves to
the other, for all choices of escape arcs.
-/

open DiscStringLink (HomotopyClass IsEscapeArc)
open unitInterval

namespace Published2.Links.LinkHomotopy

open _root_.LinkHomotopy

variable {n : ℕ} {p : Fin (n + 1) ↪ DiscStringLink.openDisc} {i : Fin (n + 1)} {α : C(I, ℂ)}

/-- Straight insertions along two arcs differ by a conjugation, by a class that the deletion of the
inserted string kills. -/
theorem exists_retract_conj {β : C(I, ℂ)} (hα : IsEscapeArc p i α) (hβ : IsEscapeArc p i β) :
    ∃ g : ConfigClass p, restrictHom i.succAboveEmb g = 1 ∧
      ∀ x, retract hα x = g * retract hβ x * g⁻¹ := by
  obtain ⟨γ, hγ, h⟩ :=
    exists_detourClass_conj (i := i) hα.2.1 hβ.2.1 (arcPath_mem hβ) (arcPath_mem hα)
  refine ⟨loopConfigClass i γ hγ,
    restrictHom_loopConfigClass_eq_one _ (fun ⟨j, hj⟩ => Fin.succAbove_ne i j hj) _ _, fun x => ?_⟩
  obtain ⟨τ, hτ⟩ := (classEquiv _).surjective (restrictHom i.succAboveEmb x)
  obtain ⟨δ, rfl⟩ := τ.exists_mk_eq
  have hδ (j) (t : I) : ‖((Config.ofDisc δ).path j t).1‖ < 1 :=
    mem_ball_zero_iff.1 (δ.strand j t).2
  change insertHom hα (restrictHom i.succAboveEmb x) =
    _ * insertHom hβ (restrictHom i.succAboveEmb x) * _
  rw [← hτ, classEquiv_mk, insertHom_eq_detourClass hα _ hδ, insertHom_eq_detourClass hβ _ hδ,
    h _ hδ]

/-- The isomorphism keeps inverses. -/
theorem classEquiv_inv (y : (HomotopyClass p)ˣ) :
    classEquiv p (↑y⁻¹ : HomotopyClass p) = (classEquiv p (y : HomotopyClass p))⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])

/-- The official partial conjugation by `y` in the group of classes of configurations. -/
theorem isPartialConj_iff (hα : IsEscapeArc p i α) (y : (HomotopyClass p)ˣ)
    (π : Equiv.Perm (HomotopyClass p)) :
    (∀ x : HomotopyClass p, ∃ k u : HomotopyClass p,
      HomotopyClass.sublinkHom i.succAboveEmb k = 1 ∧
      HomotopyClass.IsStraightInsertion i α (HomotopyClass.sublinkHom i.succAboveEmb x) u ∧
      x = k * u ∧ π x = y * k * ↑y⁻¹ * u) ↔
    ∀ x : ConfigClass p, (classEquiv p).toEquiv.permCongr π x =
      classEquiv p y * (x * (retract hα x)⁻¹) * (classEquiv p y)⁻¹ * retract hα x := by
  have hr {x u : HomotopyClass p} (hu : HomotopyClass.IsStraightInsertion i α
      (HomotopyClass.sublinkHom i.succAboveEmb x) u) :
      retract hα (classEquiv p x) = classEquiv p u := by
    rw [retract, MonoidHom.comp_apply, restrictHom_classEquiv, insertHom_classEquiv _ hu]
  rw [(classEquiv p).surjective.forall]
  refine forall_congr' fun x => ?_
  have hπ : (classEquiv p).toEquiv.permCongr π (classEquiv p x) = classEquiv p (π x) := by
    simp [Equiv.permCongr_apply]
  rw [hπ]
  constructor
  · rintro ⟨k, u, -, hu, hx, h⟩
    rw [h, hr hu, map_mul, map_mul, map_mul, classEquiv_inv, hx, map_mul, mul_inv_cancel_right]
  · intro h
    obtain ⟨u, hu⟩ := exists_isStraightInsertion hα (HomotopyClass.sublinkHom i.succAboveEmb x)
    have hx := hr hu
    obtain ⟨u, rfl⟩ := isUnit_homotopyClass u
    refine ⟨x * ↑u⁻¹, u, ?_, hu, (Units.inv_mul_cancel_right x u).symm,
      (classEquiv p).injective ?_⟩
    · rw [← (classEquiv _).map_eq_one_iff, ← restrictHom_classEquiv, map_mul, classEquiv_inv, ← hx,
        map_mul, map_inv, restrictHom_succAboveEmb_retract, mul_inv_cancel]
    · rw [h, hx]
      simp only [map_mul, classEquiv_inv]

/-- A partial conjugation of the proofs, conjugated by a class `g` that the deletion kills. -/
theorem conj_partialConj_apply (hp : OnCircle p) {g y : ConfigClass p}
    (hg : radialRetract hp i g = 1) (hy : radialRetract hp i y = 1) (x : ConfigClass p) :
    (MulAut.toPerm _ (MulAut.conj g) * partialConj hp i y hy *
      (MulAut.toPerm _ (MulAut.conj g))⁻¹) x =
      g * y * g⁻¹ * (x * (g * radialRetract hp i x * g⁻¹)⁻¹) * (g * y * g⁻¹)⁻¹ *
        (g * radialRetract hp i x * g⁻¹) := by
  have hC (z : ConfigClass p) : MulAut.toPerm _ (MulAut.conj g) z = g * z * g⁻¹ := rfl
  obtain ⟨x, rfl⟩ := (MulAut.toPerm _ (MulAut.conj g)).surjective x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply, Equiv.Perm.mul_apply,
    partialConj_apply]
  simp only [hC, map_mul, map_inv, hg]
  group

/-- **The official group of moves is the proofs' group of moves**, for points on a circle: the
isomorphism that sends the class of a string link to the class of its strands carries the official
group of moves, along any escape arcs, to the group that the proofs define with the radial arcs. -/
theorem map_moveGroup (hp : OnCircle p) {α : Fin (n + 1) → C(I, ℂ)}
    (hα : ∀ i, IsEscapeArc p i (α i)) :
    (StringLinkClass.moveGroup α).map (classEquiv p).toEquiv.permCongrHom.toMonoidHom =
      moveGroup hp := by
  have hC (g : ConfigClass p) : MulAut.toPerm _ (MulAut.conj g) ∈ moveSet hp :=
    Or.inl ⟨g, fun x => rfl⟩
  have hker (y : (HomotopyClass p)ˣ) (i : Fin (n + 1)) :
      radialRetract hp i (classEquiv p (y : HomotopyClass p)) = 1 ↔
        HomotopyClass.sublinkHom i.succAboveEmb (y : HomotopyClass p) = 1 := by
    rw [radialRetract_eq_one_iff, restrictHom_classEquiv, MulEquiv.map_eq_one_iff]
  rw [StringLinkClass.moveGroup, MonoidHom.map_closure]
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 fun τ hτ => ?_)
  · rintro _ ⟨π, ⟨g, hg⟩ | ⟨i, y, hy, hπ⟩, rfl⟩
    · refine Subgroup.subset_closure (Or.inl ⟨classEquiv p g, fun x => ?_⟩)
      obtain ⟨x, rfl⟩ := (classEquiv p).surjective x
      simp [Equiv.permCongr_apply, hg]
    · obtain ⟨g, hg, h⟩ := exists_retract_conj (hα i) (hp.isEscapeArc_radialArc i)
      rw [← radialRetract_eq_one_iff hp] at hg
      have hy' : radialRetract hp i (g⁻¹ * classEquiv p y * g) = 1 := by
        rw [map_mul, map_mul, map_inv, hg, (hker y i).2 hy]
        group
      rw [isPartialConj_iff (hα i)] at hπ
      have h1 : (classEquiv p).toEquiv.permCongrHom π = MulAut.toPerm _ (MulAut.conj g) *
          partialConj hp i _ hy' * (MulAut.toPerm _ (MulAut.conj g))⁻¹ := Equiv.ext fun x => by
        rw [conj_partialConj_apply hp hg hy', Equiv.permCongrHom_coe, hπ, h]
        simp only [radialRetract]
        group
      change (classEquiv p).toEquiv.permCongrHom π ∈ moveGroup hp
      rw [h1]
      exact mul_mem (mul_mem (Subgroup.subset_closure (hC g))
        (Subgroup.subset_closure (Or.inr ⟨i, _, hy', rfl⟩)))
        (inv_mem (Subgroup.subset_closure (hC g)))
  · suffices h : ∃ π ∈ StringLinkClass.moveGroup α, (classEquiv p).toEquiv.permCongrHom π = τ by
      rw [← MonoidHom.map_closure]
      exact h
    have hconj (g : ConfigClass p) : ∃ π ∈ StringLinkClass.moveGroup α,
        (classEquiv p).toEquiv.permCongrHom π = MulAut.toPerm _ (MulAut.conj g) := by
      obtain ⟨g, rfl⟩ := (classEquiv p).surjective g
      obtain ⟨g, rfl⟩ := isUnit_homotopyClass g
      refine ⟨g.mulLeft.trans g⁻¹.mulRight,
        Subgroup.subset_closure (Or.inl ⟨g, fun x => rfl⟩), Equiv.ext fun x => ?_⟩
      obtain ⟨x, rfl⟩ := (classEquiv p).surjective x
      change classEquiv p (↑g * (classEquiv p).symm (classEquiv p x) * ↑g⁻¹) =
        classEquiv p g * classEquiv p x * (classEquiv p g)⁻¹
      rw [MulEquiv.symm_apply_apply, map_mul, map_mul, classEquiv_inv]
    rcases hτ with ⟨g, hg⟩ | ⟨i, y, hy, rfl⟩
    · obtain ⟨π, hπ, h⟩ := hconj g
      exact ⟨π, hπ, h.trans (Equiv.ext fun x => (hg x).symm)⟩
    · obtain ⟨g, hg, h⟩ := exists_retract_conj (hα i) (hp.isEscapeArc_radialArc i)
      rw [← radialRetract_eq_one_iff hp] at hg
      obtain ⟨π, hπ, h1⟩ := hconj g
      obtain ⟨v, hv⟩ := (classEquiv p).surjective (g * y * g⁻¹)
      obtain ⟨v, rfl⟩ := isUnit_homotopyClass v
      obtain ⟨ρ, hρ⟩ := (classEquiv p).toEquiv.permCongrHom.surjective
        (MulAut.toPerm _ (MulAut.conj g) * partialConj hp i y hy *
          (MulAut.toPerm _ (MulAut.conj g))⁻¹)
      have hρ' : ρ ∈ StringLinkClass.moveGroup α := by
        refine Subgroup.subset_closure (Or.inr ⟨i, v, (hker v i).1 ?_,
          (isPartialConj_iff (hα i) v ρ).2 fun x => ?_⟩)
        · rw [hv, map_mul, map_mul, map_inv, hg, hy]
          group
        · rw [← Equiv.permCongrHom_coe, hρ, conj_partialConj_apply hp hg hy, hv, h]
          rfl
      refine ⟨π⁻¹ * ρ * π, mul_mem (mul_mem (inv_mem hπ) hρ') hπ, ?_⟩
      rw [map_mul, map_mul, map_inv, hρ, h1]
      group

end Published2.Links.LinkHomotopy
