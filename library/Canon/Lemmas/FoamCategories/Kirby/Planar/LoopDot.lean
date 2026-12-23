/-
A dot on the circle between a birth and a death.
-/
import Canon.Lemmas.FoamCategories.Kirby.BoundaryDot
import Canon.Lemmas.FoamCategories.Kirby.Planar.TopMap
import Canon.Lemmas.BarNatan.JonesWenzl.LocalMoves

/-!
# A dot on a circle

One circle is born, gets a dot and dies: the result is not zero.  Every map two degrees below
the birth is a combination of births followed by dots, and dots at boundary points slide to the
outside, where a birth and a death vanish.  As the circle is split off by delooping, the dot on
it cannot vanish as well.

## Main results

* `FoamCat.exists_addDots_of_deg_eq`: disks two degrees below the bare ones.
* `FoamCat.homMk_birth_loopDot_death_ne_zero`: birth, dot and death of a circle.
-/

open CategoryTheory BarNatan Finset

noncomputable section

namespace FoamCat

variable {R : Type} [CommRing R] {n : ℕ} {O B : Smoothing n}

/-- **Disks two degrees below the bare disks** are these with one dot. -/
theorem exists_addDots_of_deg_eq {C : DottedCobordism O B} (hC : C.IsDisks)
    (h : C.deg = (bareDisks O B).deg - 2) : ∃ p, C = (bareDisks O B).addDots p 1 := by
  obtain ⟨δ, hδ, h1, rfl⟩ := (DottedCobordism.isDisks_iff C).1 hC
  rw [deg_disks, deg_bareDisks] at h
  have hsum : ∑ r ∈ univ.image (diskCls (O := O) (O' := B)), r.sup δ = 1 := by omega
  obtain ⟨r, hr, hr1⟩ := exists_ne_zero_of_sum_ne_zero
    (s := univ.image (diskCls (O := O) (O' := B))) (f := fun r => r.sup δ) (by omega)
  obtain ⟨x, -, rfl⟩ := mem_image.1 hr
  obtain ⟨p, hp, hp1⟩ : ∃ p ∈ diskCls x, δ p ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hr1 (Nat.eq_zero_of_le_zero (Finset.sup_le fun y hy => (hno y hy).le))
  refine ⟨p, DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun y => ?_) rfl⟩
  have hp' : δ p = 1 := by have := h1 p; omega
  change δ y = 0 + if (bareDisks O B).rel.r p y then 1 else 0
  rw [Nat.zero_add]
  split_ifs with hy
  · rw [← hδ _ _ hy, hp']
  · by_contra hy0
    have hne : diskCls p ≠ diskCls y := fun e => hy (diskCls_eq_iff.1 e)
    have hle := sum_le_sum_of_subset (f := fun r => r.sup δ)
      (show ({diskCls p, diskCls y} : Finset _) ⊆ univ.image (diskCls (O := O) (O' := B)) by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact mem_image.2 ⟨_, mem_univ _, rfl⟩)
    rw [sum_pair hne, hsum] at hle
    have hsp : 1 ≤ (diskCls p).sup δ :=
      hp'.symm.le.trans (le_sup (mem_filter.2 ⟨mem_univ _, Smoothing.onCircle_refl O B p⟩))
    have hsy : 1 ≤ (diskCls y).sup δ :=
      (Nat.one_le_iff_ne_zero.2 hy0).trans
        (le_sup (mem_filter.2 ⟨mem_univ _, Smoothing.onCircle_refl O B y⟩))
    omega

/-- **A circle born, dotted and killed is not zero.** -/
theorem homMk_birth_loopDot_death_ne_zero [Nontrivial R] [IsEmpty O.Loop]
    (hB : Fintype.card B.Loop = 1) (hp : ∀ i, B.pair i = O.pair i) (l : B.Loop) :
    Cob3Dotl.homMk R (bareDisks O B) ≫ Cob3Dotl.homMk R (dotAt B (.inr (.inl l))) ≫
      Cob3Dotl.homMk R (bareDisks B O) ≠ 0 := by
  intro h0
  obtain ⟨T, ⟨C₂, h₂, c₂, d₂⟩, ⟨C₁, h₁, c₁, d₁⟩⟩ :=
    ShiftedDotted.exists_twoSummands_disks (R := R) (O := O) (O' := O) (B := B) (m := 0) (m' := 1)
      (m'' := 2) (Smoothing.Iso.refl O) hp (Fintype.equivFinOfCardEq hB).symm rfl rfl
  have hO : Fintype.card O.Loop = 0 := Fintype.card_eq_zero
  have e₁ := eq_bareDisks_of_loops_le C₁ c₁ (by rw [d₁, hB, hO]; norm_num)
  have e₂ := eq_bareDisks_of_loops_le C₂ c₂ (by rw [d₂, hB, hO]; norm_num)
  rw [e₁] at h₁
  rw [e₂] at h₂
  have hdeg : (bareDisks O B).deg = 1 := by
    rw [deg_bareDisks_eq_degree, ← degree_eq_of_eq_bareDisks e₁, d₁]
  have hsphere : Cob3Dotl.homMk R (bareDisks O B) ≫ Cob3Dotl.homMk R (bareDisks B O) = 0 :=
    (congrArg₂ (fun f g => CategoryStruct.comp (obj := Cob3Dotl R n) f g) h₁ h₂).symm.trans
      (congrArg InducedWideCategory.Hom.hom T.inr_fst)
  have key : ∀ g : Cob3Dotl.of R O ⟶ Cob3Dotl.of R B,
      Cob3Dotl.degPart R (-1) g ≫ Cob3Dotl.homMk R (bareDisks B O) = 0 := fun g => by
    refine Submodule.span_induction
      (p := fun g _ => Cob3Dotl.degPart R (-1) g ≫ Cob3Dotl.homMk R (bareDisks B O) = 0)
      ?_ (by simp) ?_ ?_ (Cob3Dotl.mem_span_isDisks R g)
    · rintro _ ⟨C, hC, rfl⟩
      have hmem := Cob3Dotl.homMk_mem_homDeg R C
      rw [← DottedCobordism.deg_eq_degree] at hmem
      by_cases e : C.deg = -1
      · rw [e] at hmem
        rw [Cob3Dotl.degPart_of_mem R hmem]
        obtain ⟨p, rfl⟩ := exists_addDots_of_deg_eq hC (by omega)
        obtain ⟨q, hq, rfl⟩ : ∃ q : Port B B,
            ((∃ i, q = .inl i) ∨ q = .inr (.inl l)) ∧ topPort O q = p := by
          have : Subsingleton B.Loop := Fintype.card_le_one_iff_subsingleton.1 hB.le
          rcases p with i | l' | l'
          · exact ⟨.inl i, Or.inl ⟨i, rfl⟩, rfl⟩
          · exact isEmptyElim l'
          · exact ⟨.inr (.inl l), Or.inr rfl, by rw [Subsingleton.elim l' l]; rfl⟩
        rw [← comp_dotAt, ← Cob3Dotl.homMk_comp, Category.assoc]
        rcases hq with ⟨i, rfl⟩ | rfl
        · rw [homMk_dotAt_comp R i, ← Category.assoc, hsphere, Limits.zero_comp]
        · exact h0
      · rw [Cob3Dotl.degPart_of_mem_of_ne R hmem e, Limits.zero_comp]
    · intro f f' _ _ hf hf'
      rw [map_add, Preadditive.add_comp, hf, hf', add_zero]
    · intro r f _ hf
      rw [map_smul, Linear.smul_comp, hf, smul_zero]
  have hinl : Cob3Dotl.degPart R (-1) T.inl.hom = T.inl.hom := by
    refine Cob3Dotl.degPart_of_mem R ?_
    have h' := T.inl.property
    change T.inl.hom ∈ Cob3Dotl.shiftedHom R _ _ at h'
    unfold Cob3Dotl.shiftedHom at h'
    rw [Cob3Dotl.homogeneous_eq_homDeg] at h'
    exact h'
  have hid : (𝟙 (Cob3Dotl.of R O) : _ ⟶ _) = 0 := by
    have e := key T.inl.hom
    rw [hinl] at e
    exact ((congrArg InducedWideCategory.Hom.hom T.inl_fst).symm.trans
      (congrArg (T.inl.hom ≫ ·) h₂)).trans e
  refine one_ne_zero (α := R) (smul_homMk_disks_eq_zero (O := O) (O' := O) (fun _ => 0)
    (fun _ _ _ => rfl) R (fun _ => Nat.zero_le 1) ?_)
  change (1 : R) • Cob3Dotl.homMk R (bareDisks O O) = 0
  rw [one_smul, bareDisks_self, Cob3Dotl.homMk_id]
  exact hid

end FoamCat

end
