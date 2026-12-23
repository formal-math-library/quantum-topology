import Canon.InfinityCat.SiftedComplete
import Canon.Lemmas.InfinityCat.MeetFamiliesColimit
import Canon.Lemmas.InfinityCat.MeetFamiliesFrame
import Canon.Lemmas.InfinityCat.SiftedDirected
import Mathlib.Data.Setoid.Basic

/-!
# Sifted shapes cannot be widened to connected ones

A finite lattice with the meet as tensor product is sifted-complete: a diagram of sifted shape
has a greatest value, and the meet with an element preserves it.  When the lattice is not
distributive, as for the partitions of three points, the meet does not preserve pushouts, the
colimits of a shape with a least vertex: such a shape is connected and not sifted.

## Main results

* `isSiftedComplete_meetFam_of_finite`: finite lattices are sifted-complete.
* `exists_isSiftedComplete_not_compatible_span`: a sifted-complete example whose tensor product
  does not preserve colimits of a small connected shape.
-/

namespace FoundationalLemmas.SiftedComplete

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat Opposite

universe u

/-- In a finite lattice a diagram of sifted shape attains its least upper bound. -/
theorem exists_eq_of_isLUB {L : Type (u + 1)} [CompleteLattice L] [Finite L] {K : SSet.{u + 1}}
    (hK : InfinityCat.IsSifted K) (p : K ⟶ nerve L) {x : L}
    (hx : IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (p.app _ k)) x) :
    ∃ k : K _⦋0⦌, nerveEquiv (p.app _ k) = x := by
  let f : K _⦋0⦌ → L := fun k ↦ nerveEquiv (p.app _ k)
  have hf : ∀ e : K _⦋1⦌, f (K.δ 1 e) ≤ f (K.δ 0 e) := fun e ↦
    ((Edge.mk (X := K) e rfl rfl).map p |> fun s ↦ (nerve.homEquiv s).le)
  have hdir : ∀ a b, ∃ j, f a ≤ f j ∧ f b ≤ f j :=
    fun a b ↦ IsSifted.exists_le_le hK f hf a b
  have hne : Nonempty (K _⦋0⦌) := hK.1
  obtain ⟨T, hT⟩ : ∃ T : Finset L, (T : Set L) = Set.range f :=
    ⟨(Set.toFinite (Set.range f)).toFinset, Set.Finite.coe_toFinset _⟩
  classical
  have key : ∀ S : Finset L, S ⊆ T → ∃ k, ∀ y ∈ S, y ≤ f k := by
    intro S
    induction S using Finset.induction with
    | empty => exact fun _ ↦ ⟨hne.some, fun y hy ↦ absurd hy (Finset.notMem_empty y)⟩
    | insert a S _ ih =>
      intro hS
      obtain ⟨k, hk⟩ := ih fun y hy ↦ hS (Finset.mem_insert_of_mem hy)
      obtain ⟨l, rfl⟩ : a ∈ Set.range f :=
        hT ▸ Finset.mem_coe.2 (hS (Finset.mem_insert_self a S))
      obtain ⟨j, h₁, h₂⟩ := hdir k l
      refine ⟨j, fun y hy ↦ ?_⟩
      obtain rfl | hy := Finset.mem_insert.1 hy
      · exact h₂
      · exact (hk y hy).trans h₁
  obtain ⟨k, hk⟩ := key T subset_rfl
  refine ⟨k, le_antisymm (hx.1 ⟨k, rfl⟩) (hx.2 ?_)⟩
  rintro y hy
  exact hk y (Finset.mem_coe.1 (hT.symm ▸ hy))

/-- A finite lattice with the meet as tensor product is sifted-complete. -/
theorem isSiftedComplete_meetFam_of_finite (L : Type (u + 1)) [CompleteLattice L] [Finite L] :
    IsSiftedComplete (MeetFam.proj L) := by
  refine ⟨MeetFam.isSymmetricMonoidal_proj L, fun K _ hK ↦
    (isCompatibleWithColimitsOfShape_id_iff K _).2
      ⟨MeetFam.hasColimitsOfShape_underlying K, fun n i W G hG ↦ ?_⟩⟩
  rw [MeetFam.eq_of_isTensorFunctor hG]
  refine PreservesColimitsOfShape.iso_comp_iso MeetFam.underlyingIso MeetFam.underlyingIso.symm
    ((preservesColimitsOfShape_nerveMap_iff _ (MeetFam.monotone_inf_right _) K).2
      fun p x hx ↦ ⟨?_, fun y hy ↦ ?_⟩)
  · rintro _ ⟨k, rfl⟩
    exact inf_le_inf_right _ (hx.1 ⟨k, rfl⟩)
  · obtain ⟨k, rfl⟩ := exists_eq_of_isLUB hK p hx
    exact hy ⟨k, rfl⟩

/-- When the meet does not distribute over one join in a complete lattice, the meet is not
compatible with the colimits of the shape of a span. -/
theorem not_isCompatibleWithColimitsOfShape_span {L : Type (u + 1)} [CompleteLattice L]
    {a b v : L} (h : (a ⊔ b) ⊓ v ≠ (a ⊓ v) ⊔ (b ⊓ v)) :
    ¬ IsCompatibleWithColimitsOfShape
      (nerve (WithBot (PUnit.{u + 2} ⊕ PUnit.{u + 2})) : SSet.{u + 1}) (𝟙 _)
      (MeetFam.proj L) := by
  intro hc
  have h₁ : PreservesColimitsOfShape
      (nerve (WithBot (PUnit.{u + 2} ⊕ PUnit.{u + 2})) : SSet.{u + 1})
      (nerveMap (MeetFam.monotone_inf_right v).functor) := by
    have h₂ := (((isCompatibleWithColimitsOfShape_id_iff _ _).1 hc).2 2 0 _ _
      (MeetFam.isTensorFunctor_tensorMap v)).iso_comp_iso
        (MeetFam.underlyingIso (L := L)).symm MeetFam.underlyingIso
    rw [MeetFam.tensorMap_eq] at h₂
    simpa using h₂
  let d : WithBot (PUnit.{u + 2} ⊕ PUnit.{u + 2}) → L :=
    fun w ↦ w.recBotCoe ⊥ (Sum.elim (fun _ ↦ a) fun _ ↦ b)
  have hd : Monotone d := by
    intro w w' hw
    induction w with
    | bot => exact bot_le
    | coe z =>
      induction w' with
      | bot => exact absurd hw (WithBot.not_coe_le_bot _)
      | coe z' =>
        rcases z with _ | _ <;> rcases z' with _ | _
        · exact le_rfl
        · exact absurd (WithBot.coe_le_coe.1 hw) Sum.not_inl_le_inr
        · exact absurd (WithBot.coe_le_coe.1 hw) Sum.not_inr_le_inl
        · exact le_rfl
  have hlub : IsLUB (Set.range fun k : (nerve (WithBot (PUnit.{u + 2} ⊕ PUnit.{u + 2})) :
      SSet.{u + 1}) _⦋0⦌ ↦ nerveEquiv ((nerveMap hd.functor).app _ k)) (a ⊔ b) := by
    refine ⟨?_, fun y hy ↦ sup_le ?_ ?_⟩
    · rintro _ ⟨k, rfl⟩
      show d (nerveEquiv k) ≤ a ⊔ b
      induction (nerveEquiv k : WithBot (PUnit.{u + 2} ⊕ PUnit.{u + 2})) with
      | bot => exact bot_le
      | coe z =>
        rcases z with _ | _
        · exact le_sup_left
        · exact le_sup_right
    · exact hy ⟨nerveEquiv.symm ↑(Sum.inl PUnit.unit : PUnit.{u + 2} ⊕ PUnit.{u + 2}), rfl⟩
    · exact hy ⟨nerveEquiv.symm ↑(Sum.inr PUnit.unit : PUnit.{u + 2} ⊕ PUnit.{u + 2}), rfl⟩
  have h₃ := (preservesColimitsOfShape_nerveMap_iff _ (MeetFam.monotone_inf_right v) _).1 h₁
    (nerveMap hd.functor) _ hlub
  refine h (le_antisymm (h₃.2 ?_) (sup_le (inf_le_inf_right v le_sup_left)
    (inf_le_inf_right v le_sup_right)))
  rintro _ ⟨k, rfl⟩
  show d (nerveEquiv k) ⊓ v ≤ (a ⊓ v) ⊔ (b ⊓ v)
  induction (nerveEquiv k : WithBot (PUnit.{u + 2} ⊕ PUnit.{u + 2})) with
  | bot => exact inf_le_left.trans bot_le
  | coe z =>
    rcases z with _ | _
    · exact le_sup_left
    · exact le_sup_right

/-- The nerve of a span is a small simplicial set that is not sifted: its two ends have no upper
bound. -/
theorem small_and_not_isSifted_span :
    (∀ m, Small.{u} ((nerve (WithBot (PUnit.{u + 2} ⊕ PUnit.{u + 2})) : SSet.{u + 1}).obj m)) ∧
      ¬ InfinityCat.IsSifted
        (nerve (WithBot (PUnit.{u + 2} ⊕ PUnit.{u + 2})) : SSet.{u + 1}) := by
  refine ⟨fun m ↦ ?_, fun hK ↦ ?_⟩
  · have : Finite (WithBot (PUnit.{u + 2} ⊕ PUnit.{u + 2})) :=
      inferInstanceAs (Finite (Option (PUnit.{u + 2} ⊕ PUnit.{u + 2})))
    have : Finite ((nerve (WithBot (PUnit.{u + 2} ⊕ PUnit.{u + 2})) : SSet.{u + 1}).obj m) := by
      refine Finite.of_injective (fun x i ↦ (x : ComposableArrows _ _).obj i) fun x y h ↦ ?_
      exact CategoryTheory.Functor.ext (fun i ↦ congrFun h i) fun _ _ _ ↦ Subsingleton.elim _ _
    exact Countable.toSmall _
  · obtain ⟨j, h₁, h₂⟩ := IsSifted.exists_le_le hK
      (fun k ↦ nerveEquiv k) (fun e ↦ ((Edge.mk
        (X := nerve (WithBot (PUnit.{u + 2} ⊕ PUnit.{u + 2}))) e rfl rfl) |>
          fun s ↦ (nerve.homEquiv s).le))
      (nerveEquiv.symm ↑(Sum.inl PUnit.unit : PUnit.{u + 2} ⊕ PUnit.{u + 2}))
      (nerveEquiv.symm ↑(Sum.inr PUnit.unit : PUnit.{u + 2} ⊕ PUnit.{u + 2}))
    rw [Equiv.apply_symm_apply] at h₁ h₂
    cases hj : (nerveEquiv j : WithBot (PUnit.{u + 2} ⊕ PUnit.{u + 2})) with
    | bot => exact WithBot.not_coe_le_bot _ (hj ▸ h₁)
    | coe z =>
      rw [hj] at h₁ h₂
      rcases z with _ | _
      · exact Sum.not_inr_le_inl (WithBot.coe_le_coe.1 h₂)
      · exact Sum.not_inl_le_inr (WithBot.coe_le_coe.1 h₁)

/-- The partitions of three points, with the meet as tensor product, are sifted-complete, and the
tensor product does not preserve the colimits of the small connected shape of a span: the shapes
of the notion cannot be widened from sifted to connected ones. -/
theorem exists_isSiftedComplete_not_compatible_span :
    IsSiftedComplete (MeetFam.proj (Setoid (ULift.{u + 1} (Fin 3)))) ∧
      ¬ IsCompatibleWithColimitsOfShape
        (nerve (WithBot (PUnit.{u + 2} ⊕ PUnit.{u + 2})) : SSet.{u + 1}) (𝟙 _)
        (MeetFam.proj (Setoid (ULift.{u + 1} (Fin 3)))) := by
  have : Finite (Setoid (ULift.{u + 1} (Fin 3))) :=
    Finite.of_injective (fun s ↦ fun x y ↦ s.r x y) fun s t h ↦
      Setoid.ext fun x y ↦ iff_of_eq (congrFun (congrFun h x) y)
  let ker (g : Fin 3 → Fin 3) : Setoid (ULift.{u + 1} (Fin 3)) := Setoid.ker fun x ↦ g x.down
  refine ⟨isSiftedComplete_meetFam_of_finite _,
    not_isCompatibleWithColimitsOfShape_span (a := ker ![0, 0, 2]) (b := ker ![0, 1, 1])
      (v := ker ![0, 1, 0]) fun h ↦ ?_⟩
  have h₁ : ((ker ![0, 0, 2] ⊔ ker ![0, 1, 1]) ⊓ ker ![0, 1, 0] :
      Setoid (ULift.{u + 1} (Fin 3))).r ⟨0⟩ ⟨2⟩ := by
    refine ⟨Setoid.trans' _ (show (ker ![0, 0, 2] ⊔ ker ![0, 1, 1]).r ⟨0⟩ ⟨1⟩ from ?_) ?_, rfl⟩
    · exact (le_sup_left : ker ![0, 0, 2] ≤ _) (show (ker ![0, 0, 2]).r ⟨0⟩ ⟨1⟩ from rfl)
    · exact (le_sup_right : ker ![0, 1, 1] ≤ _) (show (ker ![0, 1, 1]).r ⟨1⟩ ⟨2⟩ from rfl)
  have hbot : ∀ g : Fin 3 → Fin 3, (∀ x y : Fin 3, g x = g y → ![0, 1, 0] x = (![0, 1, 0] y : Fin 3)
      → x = y) → ker g ⊓ ker ![0, 1, 0] ≤ (⊥ : Setoid (ULift.{u + 1} (Fin 3))) :=
    fun g hg x y hxy ↦ ULift.ext x y (hg x.down y.down hxy.1 hxy.2)
  rw [h] at h₁
  have h₂ : (⊥ : Setoid (ULift.{u + 1} (Fin 3))).r ⟨0⟩ ⟨2⟩ :=
    sup_le (hbot _ (by decide)) (hbot _ (by decide)) h₁
  exact absurd (congrArg ULift.down (h₂ : (⟨0⟩ : ULift.{u + 1} (Fin 3)) = ⟨2⟩)) (by decide)

end FoundationalLemmas.SiftedComplete
