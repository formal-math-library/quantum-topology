import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Lemmas.Links3.Category.JordanHolderSnoc
import Canon.Other.Proofs.Category.CompositionFactors
import Canon.Published3.Category.CompositionFactors

/-!
# Sequences of composition factors

`Canon.HasCompositionFactors` says, one simple quotient after the other, that a list of classes of
simple objects is the sequence of composition factors of an object. The official
`Published3.HasCompositionFactors` reads the list off from a Jordan–Hölder series of subobjects.
-/

namespace Published3.Links.CompositionFactors

open CategoryTheory CategoryTheory.Limits TensorCat Published3.JordanHolder

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

/-- The empty list belongs to the zero objects only. -/
theorem nil_iff : HasCompositionFactors X [] ↔ IsZero X := by
  rw [← exists_jordanHolderSeries_length_eq_zero_iff]
  refine exists_congr fun s => ?_
  rw [eq_comm, List.ofFn_eq_nil_iff]

/-- The sequences of composition factors are determined step by step from the top: the
first entry is the class of a simple quotient `X / Y`, the others are a sequence of composition
factors of `Y`. -/
theorem cons_iff {a : SimpleClass C} {l : List (SimpleClass C)} :
    HasCompositionFactors X (a :: l) ↔ ∃ (Y : C) (i : Y ⟶ X) (_ : Mono i)
      (_ : Simple (cokernel i)), a = SimpleClass.mk (cokernel i) ∧ HasCompositionFactors Y l := by
  constructor
  · rintro ⟨⟨n, sub, h0, h1, hle, hs⟩, hl⟩
    rcases n with _ | n
    · simp at hl
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = sub (Fin.last n).castSucc := ⟨_, rfl⟩
    have hsubZ (j : Fin (n + 1)) : sub j.castSucc ≤ Z :=
      hZ ▸ Fin.monotone_iff_le_succ.2 hle (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last j))
    have hsub (j : Fin (n + 1)) : sub j.castSucc =
        Subobject.mk ((Subobject.mk (Subobject.ofLE _ _ (hsubZ j))).arrow ≫ Z.arrow) :=
      (congrArg Subtype.val ((Subobject.subobjectOrderIso Z).right_inv ⟨_, hsubZ j⟩)).symm
    have hle' (j : Fin n) : Subobject.mk (Subobject.ofLE _ _ (hsubZ j.castSucc)) ≤
        Subobject.mk (Subobject.ofLE _ _ (hsubZ j.succ)) :=
      Subobject.mk_le_mk_of_comm (Subobject.ofLE _ _ (hle j.castSucc)) (by simp)
    have hs' (k : Fin (n + 1)) (j : Fin n) (hk : k = j.castSucc) :
        Nonempty (cokernel (Subobject.ofLE _ _ (hle k)) ≅
          cokernel (Subobject.ofLE _ _ (hle' j))) := by
      subst hk
      exact nonempty_cokernel_iso Z.arrow (hle j.castSucc) (hle' j) (hsub _) (hsub j.succ)
    have htop : Subobject.mk (Subobject.ofLE _ _ (hsubZ (Fin.last n))) = ⊤ := by
      subst hZ
      have : IsIso (Subobject.ofLE _ _ (hsubZ (Fin.last n))) := by
        rw [Subobject.ofLE_refl]
        infer_instance
      exact Subobject.isIso_iff_mk_eq_top _ |>.1 this
    have hlast (k : Fin (n + 1)) (hk : k = Fin.last n) :
        Nonempty (cokernel (Subobject.ofLE _ _ (hle k)) ≅ cokernel Z.arrow) := by
      subst hk
      exact nonempty_cokernel_iso_top Z.arrow (hle (Fin.last n)) (by rw [← htop]; exact hsub _) h1
    have hsimple : Simple (cokernel Z.arrow) :=
      have := hs (Fin.last n)
      Simple.of_iso (hlast _ rfl).some.symm
    rw [List.ofFn_succ, List.cons.injEq] at hl
    refine ⟨_, Z.arrow, inferInstance, hsimple,
      hl.1.trans (Quotient.sound (hlast _ (Fin.rev_zero n))),
      ⟨n, fun j => Subobject.mk (Subobject.ofLE _ _ (hsubZ j)), ?_, htop, hle', fun j => ?_⟩,
      hl.2.trans (congrArg List.ofFn (funext fun j => Quotient.sound (hs' _ _ (Fin.rev_succ j))))⟩
    · exact (Subobject.mk_eq_bot_iff_zero).2
        ((h0 ▸ isZero_underlying_bot X : IsZero (sub 0 : C)).eq_of_src _ _)
    · have := hs j.castSucc
      exact Simple.of_iso (hs' _ j rfl).some.symm
  · rintro ⟨Y, i, hi, hs, rfl, t, rfl⟩
    refine ⟨snoc i t, Eq.trans ?_ (List.ofFn_succ).symm⟩
    refine congrArg₂ List.cons (Quotient.sound ?_)
      (congrArg List.ofFn (funext fun j => Quotient.sound ?_))
    · obtain ⟨e⟩ := nonempty_snoc_last i t _ (Fin.rev_zero t.length)
      exact ⟨e.symm⟩
    · obtain ⟨e⟩ := nonempty_snoc_castSucc i t _ _ (Fin.rev_succ j)
      exact ⟨e.symm⟩

/-- **Composition factors.**  A list of classes of simple objects is a sequence of composition
factors in the one sense exactly when it is one in the other. -/
theorem hasCompositionFactors_iff (l : List (Canon.SimpleClass C)) (X : C) :
    Canon.HasCompositionFactors l X ↔
      HasCompositionFactors X (l.map otherSimpleClassEquiv) := by
  induction l generalizing X with
  | nil => exact nil_iff.symm
  | cons s l ih =>
    rw [List.map_cons, cons_iff]
    constructor
    · rintro ⟨q, hq, h⟩
      have hc := Abelian.epiIsCokernelOfKernel (f := q) _ (kernelIsKernel q)
      let e : cokernel (kernel.ι q) ≅ s.rep :=
        (cokernelIsCokernel (kernel.ι q)).coconePointUniqueUpToIso hc
      have hs : Simple (cokernel (kernel.ι q)) := Simple.of_iso e
      exact ⟨kernel q, kernel.ι q, inferInstance, hs, (Canon.SimpleClass.mk_rep s).symm.trans
        (Canon.SimpleClass.mk_eq_mk_iff.2 ⟨e.symm⟩), (ih _).1 h⟩
    · rintro ⟨Y, i, hi, hs, h, hl⟩
      obtain ⟨e⟩ := Canon.SimpleClass.mk_eq_mk_iff.1 ((Canon.SimpleClass.mk_rep s).trans h)
      have e' : kernel (cokernel.π i) ≅ Y := (kernelIsKernel _).conePointUniqueUpToIso
        (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel i))
      exact ⟨cokernel.π i ≫ e.inv, inferInstance,
        ((ih _).2 hl).of_iso (kernelCompMono _ _ ≪≫ e').symm⟩

end Published3.Links.CompositionFactors
