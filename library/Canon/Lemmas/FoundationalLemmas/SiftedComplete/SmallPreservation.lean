import Canon.InfinityCat.Good
import Canon.Lemmas.InfinityCat.MeetFamiliesColimit
import Canon.Lemmas.InfinityCat.MeetFamiliesFrame
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.SiftedDirected
import Mathlib.Data.Bool.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.SetTheory.Ordinal.Family

/-!
# The tensor product is asked to preserve the small sifted colimits only

The small ordinals below a greatest element, together with one element that meets every ordinal
in the least element, form a meet-semilattice. It is sifted-complete, and the meet with that
element does not preserve the least upper bound of all small ordinals, a sifted shape that is not
small.

## Main results

* `exists_isSiftedComplete_not_preservesColimitsOfShape`: preservation of sifted colimits of any
  size does not follow from sifted-completeness.
-/

namespace FoundationalLemmas.SiftedComplete

open CategoryTheory SSet Simplicial InfinityCat Opposite

universe u

/-- A pair is of the form `(false, x)` with `x` not the greatest element, `(true, ⊥)` or
`(true, ⊤)`. -/
def IsOrdinalWithPoint (p : Bool × WithTop (WithBot Ordinal.{u})) : Prop :=
  (p.1 = true → p.2 = ⊥ ∨ p.2 = ⊤) ∧ (p.1 = false → p.2 ≠ ⊤)

/-- The small ordinals below a greatest element, with one element meeting all of them in the
least element. -/
abbrev OrdinalsWithPoint : Type (u + 1) :=
  {p : Bool × WithTop (WithBot Ordinal.{u}) // IsOrdinalWithPoint p}

/-- The componentwise meet of two of these elements is one of them. -/
theorem inf_mem_ordinalsWithPoint ⦃p q : Bool × WithTop (WithBot Ordinal.{u})⦄
    (hp : IsOrdinalWithPoint p) (hq : IsOrdinalWithPoint q) : IsOrdinalWithPoint (p ⊓ q) := by
  obtain ⟨a, x⟩ := p
  obtain ⟨b, y⟩ := q
  cases a <;> cases b <;> simp_all [IsOrdinalWithPoint]
  rcases hp with rfl | rfl <;> simp [hq]

/-- The meet is taken componentwise. -/
noncomputable instance : SemilatticeInf OrdinalsWithPoint.{u} :=
  Subtype.semilatticeInf inf_mem_ordinalsWithPoint

/-- The greatest element is the pair of the two greatest elements. -/
noncomputable instance : OrderTop OrdinalsWithPoint.{u} :=
  Subtype.orderTop ⟨fun _ => Or.inr rfl, by simp⟩

/-- The small ordinals with a point are sifted-complete for the meet, and a tensor product in one
variable does not preserve the colimit of a sifted shape that is not small. -/
theorem exists_isSiftedComplete_not_preservesColimitsOfShape :
    IsGood (MeetFam.proj OrdinalsWithPoint.{u}) ∧
      ∃ K : SSet.{u + 1}, IsSifted K ∧
        ∃ (i : Fin 2)
          (W : {j : Fin 2 // j ≠ i} → (underlying (MeetFam.proj OrdinalsWithPoint.{u}) :
            SSet.{u + 1}) _⦋0⦌)
          (G : (underlying (MeetFam.proj OrdinalsWithPoint.{u}) : SSet.{u + 1}) ⟶
            underlying (MeetFam.proj OrdinalsWithPoint.{u})),
          IsCompatibleWithColimitsOfShape.IsTensorFunctor (MeetFam.proj OrdinalsWithPoint.{u})
              (NFin.rho 2) (NFin.fold 2) i W G ∧
            ¬ PreservesColimitsOfShape K G := by
  classical
  refine ⟨⟨MeetFam.isSymmetricMonoidal_proj _, fun K hK hs => ?_⟩, ?_⟩
  · have key : ∀ p : K ⟶ nerve OrdinalsWithPoint.{u}, ∃ x,
        IsLUB (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) x ∧ ∀ v,
          IsLUB (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k) ⊓ v) (x ⊓ v) := by
      intro p
      let f : K _⦋0⦌ → OrdinalsWithPoint.{u} := fun k => nerveEquiv (p.app _ k)
      have hf : ∀ e : K _⦋1⦌, f (K.δ 1 e) ≤ f (K.δ 0 e) := fun e =>
        ((Edge.mk (X := K) e rfl rfl).map p |> fun s => (nerve.homEquiv s).le)
      have hdir := IsSifted.exists_le_le hs f hf
      obtain ⟨k₀⟩ := hs.1
      by_cases hmax : ∃ k, ∀ j, f j ≤ f k
      · obtain ⟨k, hk⟩ := hmax
        refine ⟨f k, IsGreatest.isLUB ⟨⟨k, rfl⟩, ?_⟩, fun v =>
          IsGreatest.isLUB ⟨⟨k, rfl⟩, ?_⟩⟩
        all_goals rintro _ ⟨j, rfl⟩
        · exact hk j
        · exact inf_le_inf_right v (hk j)
      · push Not at hmax
        have hF : ∀ k, (f k).1.1 = false := by
          intro k
          by_contra hk
          rw [Bool.not_eq_false] at hk
          rcases (f k).2.1 hk with hx | hx
          · obtain ⟨j, hj⟩ := hmax k
            obtain ⟨l, hkl, hjl⟩ := hdir k j
            have hl : (f l).1.1 = true := Bool.eq_true_of_true_le (hk.ge.trans hkl.1)
            rcases (f l).2.1 hl with hy | hy
            · exact hj (hjl.trans (le_of_eq (Subtype.ext (Prod.ext (hl.trans hk.symm)
                (hy.trans hx.symm)))))
            · obtain ⟨m, hm⟩ := hmax l
              exact hm ⟨(Bool.le_true _).trans hl.ge, le_top.trans hy.ge⟩
          · obtain ⟨j, hj⟩ := hmax k
            exact hj ⟨(Bool.le_true _).trans hk.ge, le_top.trans hx.ge⟩
        have hg : ∀ k, ∃ a : WithBot Ordinal.{u}, (f k).1.2 = a := fun k => by
          obtain h | ⟨a, ha⟩ := eq_or_ne ((f k).1.2) ⊤ |>.imp id WithTop.ne_top_iff_exists.1
          · exact absurd h ((f k).2.2 (hF k))
          · exact ⟨a, ha.symm⟩
        choose g hg using hg
        have : Small.{u} (K _⦋0⦌) := hK (op ⦋0⦌)
        have hbdd : BddAbove (Set.range g) := by
          refine ⟨(⨆ k, (g k).unbotD 0 : Ordinal.{u}), ?_⟩
          rintro _ ⟨k, rfl⟩
          calc g k ≤ ((g k).unbotD 0 : Ordinal.{u}) := by cases g k <;> simp
            _ ≤ _ := WithBot.coe_le_coe.2 (Ordinal.le_iSup (fun k => (g k).unbotD 0) k)
        have hne : (Set.range g).Nonempty := ⟨_, k₀, rfl⟩
        let s : OrdinalsWithPoint.{u} :=
          ⟨(false, ((sSup (Set.range g) : WithBot Ordinal.{u}) : WithTop _)),
            by simp [IsOrdinalWithPoint]⟩
        have hlub : ∀ k, f k ≤ s := fun k =>
          ⟨(hF k).le, (hg k).trans_le (WithTop.coe_le_coe.2 (le_csSup hbdd ⟨k, rfl⟩))⟩
        refine ⟨s, ⟨?_, fun y hy => ⟨Bool.false_le _, ?_⟩⟩, fun v => ⟨?_, fun y hy => ?_⟩⟩
        · rintro _ ⟨k, rfl⟩
          exact hlub k
        · obtain h | ⟨a, ha⟩ := eq_or_ne y.1.2 ⊤ |>.imp id WithTop.ne_top_iff_exists.1
          · exact le_top.trans h.ge
          · refine (WithTop.coe_le_coe.2 (csSup_le hne ?_)).trans ha.le
            rintro _ ⟨k, rfl⟩
            exact WithTop.coe_le_coe.1 ((hg k).ge.trans ((hy ⟨k, rfl⟩).2.trans ha.ge))
        · rintro _ ⟨k, rfl⟩
          exact inf_le_inf_right v (hlub k)
        · refine ⟨(inf_le_left : false ⊓ v.1.1 ≤ false).trans (Bool.false_le _),
            le_of_not_gt fun hlt => ?_⟩
          obtain ⟨h₁, h₂⟩ := lt_inf_iff.1 hlt
          obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h₁.ne_top
          change y.1.2 < _ at h₁
          rw [← ha] at h₁ h₂
          obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_csSup hne (WithTop.coe_lt_coe.1 h₁)
          exact (lt_inf_iff.2 ⟨(WithTop.coe_lt_coe.2 hk).trans_le (hg k).ge, h₂⟩).not_ge
            (ha ▸ (hy ⟨k, rfl⟩).2)
    refine (isCompatibleWithColimitsOfShape_id_iff K _).2
      ⟨HasColimitsOfShape.of_iso MeetFam.underlyingIso.symm
        ((hasColimitsOfShape_nerve_iff K).2 fun p => (key p).imp fun _ h => h.1),
        fun n i W G hG => ?_⟩
    rw [MeetFam.eq_of_isTensorFunctor hG]
    refine PreservesColimitsOfShape.iso_comp_iso MeetFam.underlyingIso MeetFam.underlyingIso.symm
      ((preservesColimitsOfShape_nerveMap_iff _ (MeetFam.monotone_inf_right _) K).2
        fun p x hx => ?_)
    obtain ⟨y, hy, hy'⟩ := key p
    obtain rfl := hx.unique hy
    exact hy' _
  · let v : OrdinalsWithPoint.{u} := ⟨(true, ⊥), by simp [IsOrdinalWithPoint]⟩
    refine ⟨nerve Ordinal.{u}, isSifted_nerve_of_semilatticeSup _, 0, _, _,
      MeetFam.isTensorFunctor_tensorMap v, fun hp => ?_⟩
    have h₁ : PreservesColimitsOfShape (nerve Ordinal.{u})
        (nerveMap (MeetFam.monotone_inf_right v).functor) := by
      have h₂ := hp.iso_comp_iso
        (MeetFam.underlyingIso (L := OrdinalsWithPoint.{u})).symm MeetFam.underlyingIso
      rw [MeetFam.tensorMap_eq] at h₂
      simpa using h₂
    let c : Ordinal.{u} → OrdinalsWithPoint.{u} := fun o =>
      ⟨(false, ((o : WithBot Ordinal.{u}) : WithTop _)), by simp [IsOrdinalWithPoint]⟩
    have hc : Monotone c := fun a b hab =>
      ⟨le_rfl, WithTop.coe_le_coe.2 (WithBot.coe_le_coe.2 hab)⟩
    have hlub : IsLUB (Set.range fun k : (nerve Ordinal.{u}) _⦋0⦌ =>
        nerveEquiv ((nerveMap hc.functor).app _ k)) ⊤ := by
      refine ⟨fun _ _ => le_top, fun y hy => ?_⟩
      have hy₂ : y.1.2 = ⊤ := by
        by_contra hne
        obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hne
        have hle : ∀ o : Ordinal.{u}, (o : WithBot Ordinal.{u}) ≤ a := fun o =>
          WithTop.coe_le_coe.1 ((hy ⟨nerveEquiv.symm o, rfl⟩).2.trans ha.ge)
        cases a with
        | bot => simpa using hle 0
        | coe a => exact (Order.lt_succ a).not_ge (WithBot.coe_le_coe.1 (hle (Order.succ a)))
      have hy₁ : y.1.1 = true := by
        by_contra hne
        exact y.2.2 (Bool.not_eq_true _ ▸ hne) hy₂
      exact ⟨(Bool.le_true _).trans hy₁.ge, hy₂.ge⟩
    let z : OrdinalsWithPoint.{u} :=
      ⟨(false, ((⊥ : WithBot Ordinal.{u}) : WithTop _)), by simp [IsOrdinalWithPoint]⟩
    have hz : z ∈ upperBounds (Set.range fun k : (nerve Ordinal.{u}) _⦋0⦌ =>
        nerveEquiv ((nerveMap hc.functor).app _ k) ⊓ v) := by
      rintro _ ⟨k, rfl⟩
      exact ⟨inf_le_left (α := Bool), inf_le_right (α := WithTop (WithBot Ordinal.{u}))⟩
    have h := (((preservesColimitsOfShape_nerveMap_iff _ (MeetFam.monotone_inf_right v) _).1 h₁
      (nerveMap hc.functor) ⊤ hlub).2 hz).1
    exact absurd h (by decide)

end FoundationalLemmas.SiftedComplete
