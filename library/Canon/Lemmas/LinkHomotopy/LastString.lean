/-
String links whose strings but the last are straight, by the class of the last string.
-/
import Canon.Knot.DiscStringLink.Splitting
import Canon.Lemmas.LinkHomotopy.Braid
import Canon.Lemmas.LinkHomotopy.Plane.Meridian

/-!
# The class of the last string

When the other strings are straight, the last string has one class in the punctured disc, the
classes multiply on stacks, every class occurs and the class determines the string link up to
link homotopy.

## Main results

* `LinkHomotopy.existsUnique_isLastStringClass`: the class is defined.
* `LinkHomotopy.exists_isLastStringClass_eq`: every class occurs.
* `LinkHomotopy.mk_eq_of_isLastStringClass`: the class determines the string link.
* `LinkHomotopy.exists_kernelHom`: the homomorphism from the fundamental group of the punctured
  disc to the kernel of deleting the last string.
-/

open Set Metric
open scoped unitInterval
open DiscStringLink (openDisc puncturedDisc IsLastStringClass HomotopyClass)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin (n + 1) ↪ openDisc}

/-- The points other than the last are the first points. -/
theorem image_compl_last (p : Fin (n + 1) ↪ openDisc) :
    (fun j => (p j : ℂ)) '' {Fin.last n}ᶜ = range fun j : Fin n => (p j.castSucc : ℂ) := by
  ext z
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj
    exact ⟨j', rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j.castSucc, Fin.castSucc_ne_last j, rfl⟩

/-- A stack of string links with straight first strings has straight first strings. -/
theorem isStraight_stack {L L' : DiscStringLink p} {i : Fin (n + 1)} (h : L.IsStraight i)
    (h' : L'.IsStraight i) : (L.stack L').IsStraight i := fun s => by
  have := congrArg Prod.fst (DiscStringLink.curve_stack L L' i s)
  split_ifs at this with hs
  · exact this.trans (h _)
  · exact this.trans (h' _)

variable {b : puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)}

/-- The last string of a string link with straight first strings, projected to the disc, avoids
the first points. -/
theorem lastString_mem {L : DiscStringLink p} (hL : ∀ j : Fin n, L.IsStraight j.castSucc) (t : I) :
    (L.strand (Fin.last n) t : ℂ) ∈ puncturedDisc fun j : Fin n => (p j.castSucc : ℂ) := by
  refine (image_compl_last p).subst
    (motive := fun S => (L.strand (Fin.last n) t : ℂ) ∈ closedBall (0 : ℂ) 1 \ S)
    ((Config.ofDisc L).horizontal_mem (i := Fin.last n) (fun j hj u => ?_) t)
  obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj
  exact hL j' u

/-- A string link with straight first strings has exactly one class of its last string. -/
theorem existsUnique_isLastStringClass (hb : (b : ℂ) = p (Fin.last n)) {L : DiscStringLink p}
    (hL : ∀ j : Fin n, L.IsStraight j.castSucc) : ∃! c, IsLastStringClass (b := b) L c := by
  let l : Path b b :=
    { toFun := fun t => ⟨L.strand (Fin.last n) t, lastString_mem hL t⟩
      continuous_toFun := (continuous_subtype_val.comp
        ((L.contMDiff_strand _).continuous.comp continuous_subtype_val)).subtype_mk _
      source' := Subtype.ext ((congrArg Prod.fst (L.curve_zero _)).trans hb.symm)
      target' := Subtype.ext ((congrArg Prod.fst (L.curve_one _)).trans hb.symm) }
  refine ⟨_, ⟨hL, l, fun t => rfl, rfl⟩, ?_⟩
  rintro c ⟨-, l', hl', rfl⟩
  rw [show l' = l from Path.ext (funext fun t => Subtype.ext (hl' t))]

/-- Every class is the class of the last string of a string link with straight first strings. -/
theorem exists_isLastStringClass_eq (hb : (b : ℂ) = p (Fin.last n))
    (c : (FundamentalGroup (puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)) b)ᵐᵒᵖ) :
    ∃ L : DiscStringLink p,
      (∀ j : Fin n, L.IsStraight j.castSucc) ∧ IsLastStringClass L c := by
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective
    (FundamentalGroup.toPath (MulOpposite.unop c))
  let l : Path (p (Fin.last n) : ℂ) (p (Fin.last n)) :=
    (γ.map continuous_subtype_val).cast hb.symm hb.symm
  obtain ⟨L, hL, -, l', hl', h⟩ := exists_discStringLink_of_loop (Fin.last n) l fun t => by
    rw [image_compl_last]
    exact (γ t).2
  have hL' : ∀ j : Fin n, L.IsStraight j.castSucc := fun j => hL _ (Fin.castSucc_ne_last j)
  refine ⟨L, hL', ?_⟩
  obtain ⟨hm, hm', hh⟩ : l'.HomotopicIn (puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)) l :=
    h.mono (image_compl_last p ▸ subset_rfl)
  refine ⟨hL', (l'.subtypeMk hm).cast (Subtype.ext hb) (Subtype.ext hb), fun t => hl' t, ?_⟩
  rw [← MulOpposite.op_unop c]
  refine congrArg MulOpposite.op (hγ.symm.trans (Path.Homotopic.Quotient.eq.2 ?_))
  exact Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => rfl) hh.symm

/-- The class of the last string determines the string link up to link homotopy. -/
theorem mk_eq_of_isLastStringClass {L L' : DiscStringLink p}
    (hL : ∀ j : Fin n, L.IsStraight j.castSucc) (hL' : ∀ j : Fin n, L'.IsStraight j.castSucc)
    {c : (FundamentalGroup (puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)) b)ᵐᵒᵖ}
    (h : IsLastStringClass L c) (h' : IsLastStringClass L' c) :
    HomotopyClass.mk L = HomotopyClass.mk L' := by
  obtain ⟨-, l, hl, rfl⟩ := h
  obtain ⟨-, l', hl', e⟩ := h'
  have hh : l.Homotopic l' := Path.Homotopic.Quotient.eq.1 (MulOpposite.op_injective e)
  refine HomotopyClass.mk_eq_mk_iff.2 (Config.homotopic_ofDisc_iff.1 ?_)
  have hs : ∀ (M : DiscStringLink p), (∀ j : Fin n, M.IsStraight j.castSucc) →
      ∀ j, j ≠ Fin.last n → ∀ t, ((Config.ofDisc M).path j t).1 = DiscStringLink.centres p j :=
    fun M hM j hj t => by
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj
      exact hM j' t
  refine Config.homotopic_of_horizontal (fun a b e => p.injective (Subtype.ext e)) (hs L hL)
    (hs L' hL') ?_
  refine Path.HomotopicIn.mono (S := puncturedDisc fun j : Fin n => (p j.castSucc : ℂ))
    ⟨lastString_mem hL, lastString_mem hL', ?_⟩ (by rw [image_compl_last]; exact subset_rfl)
  exact Path.Homotopic.of_forall_eq (fun t => Subtype.ext (hl t).symm)
    (fun t => Subtype.ext (hl' t).symm) hh

/-- The class of the last string of a stack is the product of the classes. -/
theorem isLastStringClass_stack {L L' : DiscStringLink p}
    {c c' : (FundamentalGroup (puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)) b)ᵐᵒᵖ}
    (h : IsLastStringClass L c) (h' : IsLastStringClass L' c') :
    IsLastStringClass (L.stack L') (c * c') := by
  obtain ⟨hL, l, hl, rfl⟩ := h
  obtain ⟨hL', l', hl', rfl⟩ := h'
  refine ⟨fun j => isStraight_stack (hL j) (hL' j), l.trans l', fun t => ?_, ?_⟩
  · rw [show ((L.stack L').strand (Fin.last n) t : ℂ) =
      ((L.stack L').curve (Fin.last n) t).1 from rfl, DiscStringLink.curve_stack, Path.trans_apply]
    split_ifs <;> simp [hl, hl', DiscStringLink.curve]
  · rw [← MulOpposite.op_mul]
    exact congrArg MulOpposite.op rfl

/-- Deleting the last string of a string link with straight first strings gives the trivial
class. -/
theorem sublinkHom_mk_of_isStraight {L : DiscStringLink p}
    (hL : ∀ j : Fin n, L.IsStraight j.castSucc) :
    HomotopyClass.sublinkHom (Fin.last n).succAboveEmb (HomotopyClass.mk L) = 1 := by
  rw [HomotopyClass.sublinkHom_mk, HomotopyClass.one_def]
  refine HomotopyClass.mk_eq_mk_iff.2 (Config.homotopic_ofDisc_iff.1 ?_)
  rcases n with _ | m
  · rw [show Config.ofDisc (L.sublink (Fin.last 0).succAboveEmb) =
        Config.ofDisc (DiscStringLink.trivial _) from Config.ext fun i => i.elim0]
    exact Config.Homotopic.refl _
  have hs : ∀ j t, ((Config.ofDisc (L.sublink (Fin.last (m + 1)).succAboveEmb)).path j t).1 =
      DiscStringLink.centres ((Fin.last (m + 1)).succAboveEmb.trans p) j := fun j t => by
    show (L.strand _ t : ℂ) = _
    simp only [Fin.succAboveEmb_apply, Fin.succAbove_last]
    rw [hL j t]
    simp
  refine Config.homotopic_of_horizontal
    (fun a b e => ((Fin.last (m + 1)).succAboveEmb.trans p).injective (Subtype.ext e)) (i := 0)
    (fun j _ => hs j) (fun j _ t => rfl) ?_
  have e : (Config.ofDisc (L.sublink (Fin.last (m + 1)).succAboveEmb)).horizontal 0 =
      (Config.ofDisc (DiscStringLink.trivial _)).horizontal 0 :=
    Path.ext (funext fun t => hs 0 t)
  rw [e]
  exact Path.HomotopicIn.refl (Config.horizontal_mem _ fun j _ t => rfl)

/-- The last-string classes give a homomorphism into the kernel of deleting the last string,
whose values are the string links with straight first strings. -/
theorem exists_kernelHom (hb : (b : ℂ) = p (Fin.last n)) :
    ∃ Θ : (FundamentalGroup (puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)) b)ᵐᵒᵖ →*
        HomotopyClass p,
      (∀ c, HomotopyClass.sublinkHom (Fin.last n).succAboveEmb (Θ c) = 1) ∧
      (∀ (L : DiscStringLink p) c, (∀ j : Fin n, L.IsStraight j.castSucc) →
        IsLastStringClass L c → Θ c = HomotopyClass.mk L) ∧
      ∀ c, ∃ L : DiscStringLink p, (∀ j : Fin n, L.IsStraight j.castSucc) ∧
        IsLastStringClass L c ∧ Θ c = HomotopyClass.mk L := by
  choose rep hrep hclass using fun c => exists_isLastStringClass_eq (p := p) hb c
  have hwd : ∀ (L : DiscStringLink p) c, (∀ j : Fin n, L.IsStraight j.castSucc) →
      IsLastStringClass L c → HomotopyClass.mk (rep c) = HomotopyClass.mk L :=
    fun L c hL h => mk_eq_of_isLastStringClass (hrep c) hL (hclass c) h
  refine ⟨{ toFun := fun c => HomotopyClass.mk (rep c)
            map_one' := ?_
            map_mul' := fun c c' => ?_ },
    fun c => sublinkHom_mk_of_isStraight (hrep c), hwd,
    fun c => ⟨rep c, hrep c, hclass c, rfl⟩⟩
  · rw [HomotopyClass.one_def]
    refine hwd _ 1 (fun j s => rfl) ⟨fun j s => rfl, Path.refl b, fun t => ?_, rfl⟩
    exact hb
  · rw [HomotopyClass.mk_mul_mk]
    exact hwd _ _ (fun j => isStraight_stack (hrep c j) (hrep c' j))
      (isLastStringClass_stack (hclass c) (hclass c'))

end LinkHomotopy

end
