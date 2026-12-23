/-
A combination of foams in space between two sl2 webs is zero iff it evaluates to zero.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.AllFoams
import Canon.Lemmas.FoamCategories.Sl2.Webs.FoamTransfer

/-!
# Relations between foams in space

The foams in space between two webs are 2-morphisms of `FoamCat.Sl2.AllWebs m False ℤ`
(`FoamCat.Sl2.AllWebs.existsUnique_isClassOf`). A combination of them is zero there if and only if
it evaluates to zero however it is closed off to foams without boundary. This is the relation of
Blanchet's universal construction, from which the relations of the source come.

* `FoamCat.Sl2.AllWebs.sum_smul_eq_zero_iff`: **the relations.**
-/

open CategoryTheory PresentedBicategory GlFoam GlFoam.Brick

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {m : ℕ} {ℓ ℓ' : Labels m}

attribute [local instance] InducedLinear.homPreadditive

variable {x y : AllWebs m False ℤ} {f g : x ⟶ y} {κ : Type*} (I : Finset κ) (c : κ → ℤ)
  {η : κ → (f ⟶ g)} {σ : κ → Cell}

/-- A combination of 2-morphisms is the class of the combination. -/
theorem mk_sum_smul
    (hσ : ∀ i, σ i ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (x.map labelLevel) f.hom.1 g.hom.1)
    (h : ∀ i, Hom₂.mk (relations False) (σ i) (hσ i) = (η i).hom) :
    Hom₂.mk (relations False) (∑ i ∈ I, c i • σ i)
      (sum_mem fun i _ => Submodule.smul_mem _ _ (hσ i)) = (∑ i ∈ I, c i • η i).hom := by
  classical
  induction I using Finset.induction_on with
  | empty => exact Hom₂.mk_zero
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    refine (Hom₂.mk_add (Submodule.smul_mem _ _ (hσ i)) (sum_mem fun i _ =>
      Submodule.smul_mem _ _ (hσ i))).trans (congrArg₂ (· + ·) ?_ ih)
    exact (Hom₂.mk_smul _ (hσ i)).trans (congrArg (c i • ·) (h i))

/-- It is zero if and only if the combination is a relation. -/
theorem sum_smul_eq_zero_iff_mem_ideal
    (hσ : ∀ i, σ i ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (x.map labelLevel) f.hom.1 g.hom.1)
    (h : ∀ i, Hom₂.mk (relations False) (σ i) (hσ i) = (η i).hom) :
    ∑ i ∈ I, c i • η i = 0 ↔ ∑ i ∈ I, c i • σ i ∈
      ideal ℤ Row.act Gen.reg Gen.dom Gen.cod (relations False) (x.map labelLevel)
        f.hom.1 g.hom.1 := by
  have key := mk_sum_smul I c hσ h
  refine Iff.trans ⟨fun h => key.trans (congrArg Bicategory.InducedBicategory.Hom₂.hom h),
    fun h => Bicategory.InducedBicategory.hom₂_ext (key.symm.trans h)⟩ Hom₂.mk_eq_zero_iff

/-- The heights of a 1-morphism are a web between the labels. -/
theorem isWeb_hom {x y : AllWebs m False ℤ} (hx : x = some ℓ) (hy : y = some ℓ') (f : x ⟶ y) :
    IsWeb ℓ ℓ' (height (labelLevel ℓ) f.hom.1) := by
  subst hx hy
  exact (isWeb_height f.hom.2).1

/-- **A combination of foams in space is zero** if and only if it evaluates to zero however it is
closed off. -/
theorem sum_smul_eq_zero_iff {x y : AllWebs m False ℤ} (hx : x = some ℓ) (hy : y = some ℓ')
    (f g : x ⟶ y) :
    ∃ N : ℕ, ∀ (k e s t t' a : ℕ) (U : Set (ℝ × ℝ)), N ≤ k → N ≤ e → N ≤ s → N ≤ t →
      f.hom.1.length + t = g.hom.1.length + t' →
        IsLadderDisc (k + m + e) (s + f.hom.1.length + t) a U → ∀ {κ : Type} (I : Finset κ)
          (c : κ → ℤ) {P : κ → LocalTerm 2} {η : κ → (pad s t f ⟶ pad s t' g)},
          (∀ i, IsPiece (k + m + e) k a U (labelLevel ℓ) (padRows s t f.hom.1)
            (padRows s t' g.hom.1) (P i)) → (∀ i, IsClassOf (k + m + e) k a U ℓ (P i) (η i)) →
          (∑ i ∈ I, c i • η i = 0 ↔ ∀ {H H' : ℤ × ℤ →₀ ℤ} (V : κ → FoamBetween (web H) (web H')),
            SeenAt (k + m + e) (s + f.hom.1.length + t) a (k, s) (height (labelLevel ℓ) f.hom.1)
              (height (labelLevel ℓ) g.hom.1) H H' → (∀ i, (P i).IsRealizedBy U (V i)) →
                ∀ (A : FoamBetween .empty (web H)) (B : FoamBetween (web H') .empty),
                  ∑ i ∈ I, c i • oppositeValue
                    (((A.stack (V i)).stack B).toDecoratedFoam.polynomialValue 2 ℤ) = 0) := by
  obtain ⟨θ, φ, hθ, hφθ, hφ, hφ0, hvar⟩ := exists_oppositeVars
  obtain ⟨g₀, hg₀⟩ := exists_gauge 2
  have hxl : Option.map labelLevel x = some (labelLevel ℓ) := congrArg _ hx
  have hf := isWeb_hom hx hy f
  have hg := isWeb_hom hx hy g
  obtain ⟨N₁, h₁⟩ := hf.exists_sameRows hg
  obtain ⟨N₂, h₂⟩ := hf.exists_seenAt hg
  refine ⟨N₁ + N₂, fun k e s t t' a U hk he hs ht hlen hU κ I c P η hP hη => ?_⟩
  have hL : (padRows s t f.hom.1).length = s + f.hom.1.length + t := by simp [padRows, add_assoc]
  have hsum : (padRows s t f.hom.1).sum = (padRows s t' g.hom.1).sum := Finsupp.ext fun i => by
    subst hx hy
    exact add_left_cancel ((eq_of_wordAct_eq (pad s t f).hom.2 i).symm.trans
      (eq_of_wordAct_eq (pad s t' g).hom.2 i))
  choose σ hσ hση hev using hη
  refine (sum_smul_eq_zero_iff_mem_ideal I c hσ hση).trans (.trans (congrArg (fun z =>
    ∑ i ∈ I, c i • σ i ∈ ideal ℤ Row.act Gen.reg Gen.dom Gen.cod (relations False) z
      (padRows s t f.hom.1) (padRows s t' g.hom.1)) hxl).to_iff ?_)
  replace hσ : ∀ i, σ i ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some (labelLevel ℓ))
      (padRows s t f.hom.1) (padRows s t' g.hom.1) := fun i => hxl ▸ hσ i
  let τ := ∑ i ∈ I, c i • σ i
  have hτ : τ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some (labelLevel ℓ))
      (padRows s t f.hom.1) (padRows s t' g.hom.1) :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (hσ i)
  have hval : ∀ {H H' : ℤ × ℤ →₀ ℤ} (V : κ → FoamBetween (web H) (web H')),
      SeenAt (k + m + e) (padRows s t f.hom.1).length a (k, 0)
        (height (labelLevel ℓ) (padRows s t f.hom.1))
        (height (labelLevel ℓ) (padRows s t' g.hom.1)) H H' → (∀ i, (P i).IsRealizedBy U (V i)) →
      (place (k, 0) (draw τ), fun A B => ∑ i ∈ I, c i • oppositeValue
        (((A.stack (V i)).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
          frameValues (k + m + e) (padRows s t f.hom.1).length H H' := fun V hH hV => by
    refine (congrArg (· ∈ frameValues (k + m + e) (padRows s t f.hom.1).length _ _) ?_).mp
      (sum_mem fun i (_ : i ∈ I) => Submodule.smul_mem _ (c i) (hev i _ _ (V i) hH (hV i)))
    refine Prod.ext ?_ (funext₂ fun A B => ?_)
    · rw [map_sum, map_sum, Prod.fst_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_zsmul, map_zsmul]
        rfl
    · simp [Prod.snd_sum]
  constructor
  · intro hid H H' V hH hV A B
    rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simp
    obtain ⟨n, hn⟩ := exists_moveHom_eq_zero hφ hφ0 hvar (isFinite_labelLevel ℓ) hid
    obtain ⟨H₁, H₁', hH₁, hbox, hext⟩ := h₂ k e s (s + f.hom.1.length + t) a (n + s) (by omega)
      (by omega) (by omega) (by omega)
    obtain ⟨ho, hrows⟩ := h₁ k e s (s + f.hom.1.length + t) a (by omega) (by omega) (by omega)
      (by omega) hH₁
    have hseen : ∀ {G G' : ℤ × ℤ →₀ ℤ}, SeenAt (k + m + e) (s + f.hom.1.length + t) a (k, s)
        (height (labelLevel ℓ) f.hom.1) (height (labelLevel ℓ) g.hom.1) G G' →
          SeenAt (k + m + e) (padRows s t f.hom.1).length a (k, 0)
            (height (labelLevel ℓ) (padRows s t f.hom.1))
            (height (labelLevel ℓ) (padRows s t' g.hom.1)) G G' := fun h =>
      seenAt_padRows.2 (hL ▸ h)
    choose W hW using fun i => hP i H₁ H₁' (hseen hH₁)
    have hzero : ∀ w (b : HeightFamily H₁ 2), moveHom φ (place (k, 0) (draw τ)) w b.1 = 0 :=
      fun w b => by
        have hb : movePair ((k : ℤ), 0) (familyEquiv (-((k : ℤ), 0)) H₁ b).1 = b.1 :=
          funext fun x => by
            have := moveHeight_neg_moveHeight (-((k : ℤ), 0)) (b.1 x)
            rw [neg_neg] at this
            exact this
        rw [← hb, moveHom_place]
        refine hn _ 0 (fun ⟨i, j⟩ hp => ?_) _ _
        rw [mem_box] at hp
        have := hbox i (j - s) (mem_box.2 (by simp only at hp ⊢; omega))
        rw [height_padRows, zero_add, moveHeight_apply, neg_neg, ← this]
        simp
    let F₀ := place (k, 0) (draw (σ i₀))
    have key : ∀ {G G' : ℤ × ℤ →₀ ℤ} {V : FoamBetween (web G) (web G')},
        SeenAt (k + m + e) (s + f.hom.1.length + t) a (k, s) (height (labelLevel ℓ) f.hom.1)
          (height (labelLevel ℓ) g.hom.1) G G' → (P i₀).IsRealizedBy U V →
            HasMatrix φ F₀ (familyMatrix φ g₀ V) := fun hG hV =>
      hasMatrix_of_value_eq hφθ hφ hg₀ (frameValues_le (hev i₀ _ _ _ (hseen hG) hV))
        fun _ _ _ _ => rfl
    have e₁ : HasMatrix φ (F₀ + place (k, 0) (draw τ)) (familyMatrix φ g₀ (W i₀)) := fun v b₀ => by
      rw [map_add, LinearMap.add_apply, Pi.add_apply, hzero, add_zero]
      exact key hH₁ (hW i₀) v b₀
    have e₂ : _ ∧ HasMatrix φ (F₀ + place (k, 0) (draw τ)) (familyMatrix φ g₀ (V i₀)) :=
      e₁.transfer hφ hg₀ hU (hrows hH).1 ho (hH₁.add_eq hH) (hext hH)
      ⟨_, hL ▸ add_mem (hev i₀ _ _ _ (hseen hH₁) (hW i₀)) (hval W (hseen hH₁) hW), rfl⟩ (hW i₀)
      (hV i₀)
    refine hθ ?_
    refine (map_iSup_compositeValue hφθ hφ hg₀ (frameValues_le (hval V (hseen hH) hV)) A B).trans ?_
    rw [vectorSum_apply, map_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    have e₃ := (e₂.2 (covectorFun φ g₀ B) b).trans (key hH (hV i₀) _ b).symm
    rw [map_add] at e₃
    exact (congrArg _ ((add_eq_left (a := moveHom φ F₀ (covectorFun φ g₀ B) b.1)).1 e₃)).trans
      (mul_zero _)
  · intro h0
    refine mem_ideal_of_mem_frameValues (M := k + m + e) (k := k) (a := a)
      (isFinite_labelLevel ℓ) hsum hτ fun H H' hH => ?_
    choose V hV using fun i => hP i H H' hH
    have := hval V hH hV
    convert this using 2
    refine (funext₂ fun A B => h0 V ?_ hV A B).symm
    rw [← hL]
    exact seenAt_padRows.1 hH

end FoamCat.Sl2.AllWebs
