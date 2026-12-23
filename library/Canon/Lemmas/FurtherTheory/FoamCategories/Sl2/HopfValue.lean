/-
The complexes of two circles that cross twice.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.CrossingInverse
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.CurlValue
import Canon.Lemmas.FoamCategories.Invariance.CommutingComplexes

/-!
# The complex of the Hopf link

The complex of two positive crossings between a strand and a circle beside it is the sum of two
shifted strands, in the homological degrees `0` and `2`. When the strand is part of a second circle
this is the Hopf link, whose complex has two summands in each of the two degrees.

* `FurtherTheory.LinkValues.nonempty_clasp`: a strand and a circle that cross twice.
* `FurtherTheory.LinkValues.nonempty_hopf`: the Hopf link.
-/

open CategoryTheory Bicategory Limits PresentedBicategory HomologicalComplex
open FoamCat FoamCat.Sl2 MatrixFactorization FurtherTheory.SkewHowe

noncomputable section

universe w v u

namespace FurtherTheory.LinkValues

/-- A decomposition from the maps of the second Reidemeister move. -/
theorem exists_iso_of_cancelling {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]
    {A B M : V} {f : A ⟶ M} {r : M ⟶ A} {s : B ⟶ M} {g : M ⟶ B} {X : A ⟶ M} {Y : M ⟶ B}
    (hfr : f ≫ r = 𝟙 A) (hsg : s ≫ g = 𝟙 B) (hsr : s ≫ r = 0) (htot : r ≫ X + Y ≫ s = 𝟙 M) :
    ∃ ψ : M ≅ B ⊞ A, IsIso (f ≫ ψ.hom ≫ biprod.snd) := by
  have hsY : s ≫ Y = 𝟙 B := by
    have h := congrArg (s ≫ · ≫ g) htot
    simpa [reassoc_of% hsr, hsg] using h
  have hX : X = f - f ≫ Y ≫ s := by
    have h := congrArg (f ≫ ·) htot
    simp only [Preadditive.comp_add, reassoc_of% hfr, Category.comp_id] at h
    exact eq_sub_of_add_eq h
  refine ⟨⟨biprod.lift Y r, biprod.desc s X, ?_, ?_⟩, ?_⟩
  · rw [biprod.lift_desc, add_comm, htot]
  · ext <;> simp [hsY, hsr, hX, hfr]
  · rw [biprod.lift_snd, hfr]
    infer_instance

/-- Composing a 1-morphism with a complex is composing it with the terms. -/
def singleHcompIso {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B] {a b c : B} (f : a ⟶ b)
    (K : BoundedHomComplex b c) :
    haveI : ((precomposing a b c).obj f).Additive := precomposing_obj_additive a b c f
    (hcompComplex (singleComplex f) K).1 ≅
      (((precomposing a b c).obj f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1 :=
  haveI := precomposing_additive a b c
  haveI : ∀ g : a ⟶ b, ((precomposing a b c).obj g).Additive := precomposing_obj_additive a b c
  haveI : HasZeroObject (a ⟶ b) := hasZeroObject_of_hasFiniteBiproducts _
  haveI : HasMapBifunctor ((single (a ⟶ b) (ComplexShape.up ℤ) 0).obj f) K.1
      (precomposing a b c) (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded (precomposing a b c) (singleComplex f).2 K.2
  (mapBifunctorSingleIso (precomposing a b c) f K.1).symm

variable {m : ℕ} {ℓ μ ν ξ : Labels m} {c d : Step m}
  {i : Fin (m - 1)} {w : List (Letter m)}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- Two ladders above each other are two shifted ladders; on one of them the saddle that creates
the lower of the two is the identity. -/
theorem exists_two_ladders (hμ : wordAct Rung.act [.single c.reverse] (some ℓ) = some μ)
    (hl : μ (Step.left ((1, i) : Step m)) = 1) (hr : μ (Step.right ((1, i) : Step m)) = 1)
    {t t₁ t₂ : ℤ} (h₁ : t₁ = t + 1) (h₂ : t₂ = t - 1) {u v : List (Rung m)}
    (hu : u = [.single c] ++ iWord ((1, i) : Step m) ++ [.single c.reverse])
    (hv : v = [.single c] ++ (iWord ((1, i) : Step m) ++ iWord ((1, i) : Step m)) ++
      [.single c.reverse]) {hV : wordAct Rung.act u (some ℓ) = some ℓ}
    {hVV : wordAct Rung.act v (some ℓ) = some ℓ}
    (hf : foamCell (some ℓ) ([.single c] ++ iWord ((1, i) : Step m)) (.create (downStep i))
      [.single c.reverse] ∈ cellsDeg (some ℓ) u v (t₁ - t)) :
    ∃ ψ : FoamZero.web v t hVV ≅ FoamZero.web u t₂ hV ⊞ FoamZero.web u t₁ hV,
      IsIso ((webHom hf : FoamZero.web u t₁ hV ⟶ FoamZero.web v t hVV) ≫ ψ.hom ≫ biprod.snd) := by
  subst hu hv
  subst h₁ h₂
  obtain ⟨r, s, X, Y, hf', hg, hr', hs, hX, hY, h₁, h₂, h₃, h₄⟩ := exists_cancelling_foams i hl hr
  have w := fun {u v : List (Rung m)} {x : Cell m} {d : ℤ} (h : x ∈ cellsDeg (some μ) u v d) =>
    whisk_mem_cellsDeg' [Rung.single c] [.single c.reverse] hμ h
  have wI := fun {u v : List (Rung m)} {x : Cell m} (h : x ∈ foamIdeal (some μ) u v) =>
    whisk_mem_foamIdeal [Rung.single c] [.single c.reverse] hμ h
  have hF : whisk ℤ [Rung.single c] [.single c.reverse] (foamCell (some μ) (iWord ((1, i) : Step m))
      (.create (downStep i)) []) = foamCell (some ℓ) ([.single c] ++ iWord ((1, i) : Step m))
        (.create (downStep i)) [.single c.reverse] := by
    rw [← hμ, whisk_foamCell, List.nil_append]
  have k₁ := wI h₁
  have k₂ := wI h₂
  have k₃ := wI h₃
  have k₄ := wI h₄
  rw [map_sub, map_mul, map_one] at k₁ k₂
  rw [map_sub, map_add, map_mul, map_mul, map_one] at k₄
  rw [map_mul] at k₃
  rw [hF] at k₁
  refine exists_iso_of_cancelling (r := webHom (cellsDeg_of_eq (w hr') (by ring)))
    (s := webHom (cellsDeg_of_eq (w hs) (by ring))) (g := webHom (cellsDeg_of_eq (w hg) (by ring)))
    (X := webHom (cellsDeg_of_eq (w hX) (by ring))) (Y := webHom (cellsDeg_of_eq (w hY) (by ring)))
    ?_ ?_ ?_ ?_
  · exact (webHom_comp_eq _ _ _ k₁).trans webHom_one
  · exact (webHom_comp_eq _ _ _ k₂).trans webHom_one
  · exact (webHom_comp_eq _ _ (zero_mem _) (by rwa [sub_zero])).trans webHom_zero
  · rw [webHom_comp, webHom_comp, ← webHom_add, ← webHom_one]
    exact webHom_eq_iff.2 (foamIdeal_le_zeroIdeal k₄)

/-- The webs of the smoothings of two crossings between two opposite rungs. The first entry is the
smoothing of the upper crossing, the second one says whether that of the lower crossing differs. -/
def claspWeb (c : Step m) (i : Fin (m - 1)) : Bool × Bool → List (Rung m)
  | (false, false) => [.single c, .single c.reverse]
  | (_, true) => [.single c] ++ iWord ((1, i) : Step m) ++ [.single c.reverse]
  | (true, false) => [.single c] ++ (iWord ((1, i) : Step m) ++ iWord ((1, i) : Step m)) ++
      [.single c.reverse]

/-- The homological degrees of the smoothings of two crossings. -/
def claspDegree : Bool × Bool → ℤ
  | (false, false) => 0
  | (_, true) => 1
  | (true, false) => 2

/-- The complex of two positive crossings between two opposite rungs. -/
theorem exists_isWebComplex_clasp
    (hμ : wordAct Rung.act [.single c.reverse] (some ℓ) = some μ)
    (hl : μ (Step.left ((1, i) : Step m)) = 1) (hr : μ (Step.right ((1, i) : Step m)) = 1)
    (hw : wordAct Letter.act [.rung (.single c), .crossing (1, i), .crossing (1, i),
      .rung (.single c.reverse)] (some ℓ) = some ℓ) :
    ∃ M : Bool × Bool → Bool × Bool → Cell m,
      M (false, false) (false, true) =
          foamCell (some ℓ) [.single c] (.create (downStep i)) [.single c.reverse] ∧
        M (true, true) (true, false) = foamCell (some ℓ) ([.single c] ++ iWord ((1, i) : Step m))
          (.create (downStep i)) [.single c.reverse] ∧
        IsWebComplex (wordComplex _ hw).1 (claspWeb c i) claspDegree M := by
  have h₁ : wordAct Letter.act [.rung (.single c.reverse)] (some ℓ) = some μ := hμ
  let e : Bool × Bool ≃ (PUnit.{1} × Bool) × Bool :=
    ⟨fun x => ((⟨⟩, xor x.1 x.2), x.1), fun y => (y.2, xor y.2 y.1.2), fun x => by simp,
      fun y => by simp⟩
  have h₂ : whisk ℤ [] [Rung.single c.reverse] (saddle (some μ) [] (1, i) []) =
      foamCell (some ℓ) [] (.create (downStep i)) [.single c.reverse] := by
    rw [← hμ, whisk_saddle]
    rfl
  have h₃ : ∀ p q, whisk ℤ p [] (foamCell (some ℓ) q (.create (downStep i))
      [.single c.reverse]) = foamCell (some ℓ) (p ++ q) (.create (downStep i))
        [.single c.reverse] := fun p q => whisk_foamCell (x := some ℓ) p [] q _ _
  refine ⟨_, ?_, ?_, (isWebComplex_rung _ hw (isWebComplex_crossing _ hl hr
    (isWebComplex_crossing h₁ hl hr (isWebComplex_rung rfl h₁
      (isWebComplex_nil rfl))))).reindex e
        (fun x => by rcases x with ⟨_ | _, _ | _⟩ <;> simp [claspWeb, e, Block.web])
        (fun x => by rcases x with ⟨_ | _, _ | _⟩ <;> simp [claspDegree, e, Block.degree])
        fun _ _ => rfl⟩ <;>
  simp [e, Block.web, h₂, h₃]

/-- **A strand and a circle beside it that cross twice**, positively, are two shifted strands, in
the degrees `0` and `2`. -/
theorem nonempty_clasp (i : Fin (m - 1)) (hs : ℓ c.source = 0) (ht : ℓ c.target = 2)
    (hac : (Step.left ((1, i) : Step m) = c.right ∧ ℓ (Step.right ((1, i) : Step m)) = 1) ∨
      (Step.right ((1, i) : Step m) = c.left ∧ ℓ (Step.left ((1, i) : Step m)) = 1))
    (hw : wordAct Letter.act [.rung (.single c), .crossing (1, i), .crossing (1, i),
      .rung (.single c.reverse)] (some ℓ) = some ℓ)
    [HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ))] :
    Nonempty (HomotopyEquiv (wordComplex _ hw).1
      ((single _ (ComplexShape.up ℤ) 0).obj (FoamZero.web [] 1 (wordAct_nil (some ℓ))) ⊞
        (single _ (ComplexShape.up ℤ) 2).obj (FoamZero.web [] (-3) (wordAct_nil (some ℓ))))) := by
  obtain ⟨μ, hμ, hl, hr⟩ := exists_middle_one hs ht hac
  obtain ⟨M, hM₁, hM₂, h⟩ := exists_isWebComplex_clasp hμ hl hr hw
  obtain ⟨hu, hm, A, φ, hd, hmat⟩ := exists_splitting h
  have hz := hM₁ ▸ hm (false, false) (false, true)
  have hf := hM₂ ▸ hm (true, true) (true, false)
  obtain ⟨ψ, hψ, -⟩ := exists_turn (a := downStep i) hs ht hac (t := -0) (t₁ := -1) (t₂ := 1)
    (by norm_num) (by norm_num) (hW := hu (false, false)) (hV := hu (false, true)) hz
    (cellsDeg_of_eq (cut_mem hs ht hac) (by norm_num))
  obtain ⟨χ, hχ⟩ := exists_two_ladders hμ hl hr (t := -2) (t₁ := -1) (t₂ := -3) (by norm_num)
    (by norm_num) rfl rfl (hV := hu (true, true)) (hVV := hu (true, false)) hf
  obtain ⟨β⟩ := (ladderIso_joined (a := downStep i) hs ht hac).nonempty_webIso
    (hu := hu (false, true)) (hv := wordAct_nil (some ℓ)) (-3)
  refine nonempty_homotopyEquiv_of_edges A (U := fun b => match b with
      | false => FoamZero.web [] 1 (wordAct_nil (some ℓ))
      | true => FoamZero.web _ (-3) (hu (true, true)))
    (L := fun b => match b with
      | false => FoamZero.web [] (-1) (wordAct_nil (some ℓ))
      | true => FoamZero.web _ (-1) (hu (true, true)))
    (fun b => match b with
      | false => φ (false, false) ≪≫ ψ
      | true => φ (true, false) ≪≫ χ)
    ((sumSplitting (Splitting.single _ 0) (Splitting.single _ 2)).reindex
      Equiv.boolEquivPUnitSumPUnit.symm)
    (fun b => match b with
      | false => Iso.refl _
      | true => β.symm) (fun b => by rw [hd]; cases b <;> rfl) (fun b b' => ?_)
    (μ := fun b => cond b 1 0) (fun b b' h => by cases b <;> cases b' <;> simp_all) fun b => ?_
  · cases b <;> cases b'
    exacts [show (0 : ℤ) ≠ 0 + 1 by norm_num, show (2 : ℤ) ≠ 0 + 1 by norm_num,
      show (0 : ℤ) ≠ 2 + 1 by norm_num, show (2 : ℤ) ≠ 2 + 1 by norm_num]
  · cases b
    · refine Or.inl ⟨by rw [hd]; rfl, by rw [hd]; rfl, ?_⟩
      rw [hmat, webHom_congr (hd := hz) hM₁]
      exact isIso_summand (φ (false, false)) ψ (φ (false, true)) hψ
    · refine Or.inr ⟨by rw [hd]; rfl, by rw [hd]; rfl, ?_⟩
      rw [hmat, webHom_congr (hd := hf) hM₂]
      exact isIso_summand' (φ (true, false)) χ (φ (true, true)) hχ

/-- Composition with two 1-morphisms, the first of them below. -/
abbrev between {x y z x' : FoamZero m} (f : x ⟶ y) (g : z ⟶ x') : (y ⟶ z) ⥤ (x ⟶ x') :=
  (precomposing x y z).obj f ⋙ (postcomposing x z x').obj g

instance {x y z x' : FoamZero m} (f : x ⟶ y) (g : z ⟶ x') : (between f g).Additive :=
  haveI := precomposing_obj_additive x y z f
  inferInstance

/-- The complex of a composite of one divided power. -/
theorem nonempty_wordComplex_rung {l : Rung m}
    (h : (Letter.rung l).act (some ℓ) = some μ) :
    Nonempty ((wordComplex [.rung l] h).1 ≅ (singleComplex
      (FoamZero.web [l] 0 (show wordAct Rung.act [l] (some ℓ) = some μ from h))).1) := by
  have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some μ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨e⟩ := nonempty_wordComplex_single (.rung l) h
  obtain ⟨f⟩ := nonempty_rung_iso l h
  exact ⟨e ≪≫ f⟩

/-- A composite between two divided powers. -/
theorem nonempty_between {l l' : Rung m} (hl' : (Letter.rung l').act (some ℓ) = some μ)
    (hw : wordAct Letter.act w (some μ) = some ν) (hl : (Letter.rung l).act (some ν) = some ξ)
    (h : wordAct Letter.act (.rung l :: (w ++ [.rung l'])) (some ℓ) = some ξ) :
    Nonempty (HomotopyEquiv (wordComplex (.rung l :: (w ++ [.rung l'])) h).1
      (((between (FoamZero.web [l'] 0 hl') (FoamZero.web [l] 0 hl)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (wordComplex w hw).1)) := by
  have hwv : wordAct Letter.act (w ++ [.rung l']) (some ℓ) = some ν := by
    rw [wordAct_append, ← hw, ← hl']
    rfl
  obtain ⟨e₁⟩ := nonempty_wordComplex_append hwv (w := [.rung l]) hl h
  obtain ⟨e₂⟩ := nonempty_wordComplex_append (v := [.rung l']) hl' hw hwv
  obtain ⟨e₃⟩ := nonempty_wordComplex_rung hl'
  obtain ⟨e₄⟩ := nonempty_wordComplex_rung hl
  exact ⟨((HomotopyEquiv.ofIso e₁).trans (hcompComplexHomotopyEquiv
    ((HomotopyEquiv.ofIso e₂).trans (hcompComplexHomotopyEquiv (.ofIso e₃) (.refl _)))
      (.ofIso e₄))).trans (.ofIso (hcompComplexSingleIso _ _ ≪≫
        (Functor.mapHomologicalComplex _ _).mapIso (singleHcompIso _ _)))⟩

/-- A strand labelled `1` between two opposite rungs is a circle. -/
theorem nonempty_circle (hs : ℓ d.source = 0) (ht : ℓ d.target = 2) {t t₁ t₂ : ℤ}
    (h₁ : t₁ = t - 1) (h₂ : t₂ = t + 1)
    (hμ : wordAct Rung.act [.single d.reverse] (some ℓ) = some μ)
    (hℓ : wordAct Rung.act [.single d] (some μ) = some ℓ) :
    Nonempty ((between (FoamZero.web [.single d.reverse] 0 hμ)
      (FoamZero.web [.single d] 0 hℓ)).obj (FoamZero.web [] t (wordAct_nil (some μ))) ≅
        FoamZero.web [] t₁ (wordAct_nil (some ℓ)) ⊞
          FoamZero.web [] t₂ (wordAct_nil (some ℓ))) := by
  obtain ⟨e⟩ := (splitsTwo_circle hs ht).nonempty_webIso
    (hu := wordAct_digon (by simp [ht]) (by simp [hs])) (hv := wordAct_nil (some ℓ)) (0 + t + 0)
  exact ⟨whiskerRightIso (webCompIso hμ 0 (wordAct_nil (some μ)) t) _ ≪≫
    webCompIso _ (0 + t) hℓ 0 ≪≫ e ≪≫ biprod.mapIso
      (eqToIso (congrArg (FoamZero.web [] · (wordAct_nil (some ℓ))) (by omega)))
      (eqToIso (congrArg (FoamZero.web [] · (wordAct_nil (some ℓ))) (by omega)))⟩

/-- **The complex of the Hopf link**, two circles that cross twice positively: two summands in
degree `0` and two in degree `2`. -/
theorem nonempty_hopf (i : Fin (m - 1)) (hds : ℓ d.source = 0) (hdt : ℓ d.target = 2)
    (hμ : wordAct Rung.act [.single d.reverse] (some ℓ) = some μ)
    (hs : μ c.source = 0) (ht : μ c.target = 2)
    (hac : (Step.left ((1, i) : Step m) = c.right ∧ μ (Step.right ((1, i) : Step m)) = 1) ∨
      (Step.right ((1, i) : Step m) = c.left ∧ μ (Step.left ((1, i) : Step m)) = 1))
    (hw : wordAct Letter.act [.rung (.single d), .rung (.single c), .crossing (1, i),
      .crossing (1, i), .rung (.single c.reverse), .rung (.single d.reverse)] (some ℓ) = some ℓ)
    [HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ))] :
    Nonempty (HomotopyEquiv (wordComplex _ hw).1
      ((single _ (ComplexShape.up ℤ) 0).obj (FoamZero.web [] 0 (wordAct_nil (some ℓ)) ⊞
          FoamZero.web [] 2 (wordAct_nil (some ℓ))) ⊞
        (single _ (ComplexShape.up ℤ) 2).obj (FoamZero.web [] (-4) (wordAct_nil (some ℓ)) ⊞
          FoamZero.web [] (-2) (wordAct_nil (some ℓ))))) := by
  obtain ⟨μ', hμ', hl, hr⟩ := exists_middle_one hs ht hac
  have h₁ : wordAct Letter.act [.rung (.single c.reverse)] (some μ) = some μ' := hμ'
  have h₂ : wordAct Letter.act [.rung (.single c), .crossing (1, i), .crossing (1, i),
      .rung (.single c.reverse)] (some μ) = some μ := by
    refine (congrArg (Letter.rung (.single c)).act
      (wordAct_crossing (wordAct_crossing h₁ hl hr) hl hr)).trans ?_
    rw [← hμ']
    exact wordAct_digon (by simp [ht]) (by simp [hs])
  have hℓ : wordAct Rung.act [.single d] (some μ) = some ℓ := by
    rw [← hμ]
    exact wordAct_digon (by simp [hdt]) (by simp [hds])
  have : HasZeroObject (FoamZero.obj m (some μ) ⟶ FoamZero.obj m (some μ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  let H := between (FoamZero.web [.single d.reverse] 0 hμ) (FoamZero.web [.single d] 0 hℓ)
  have := preservesBinaryBiproducts_of_preservesBiproducts
    (H.mapHomologicalComplex (ComplexShape.up ℤ))
  obtain ⟨e₁⟩ := nonempty_between (l := .single d) (l' := .single d.reverse) hμ h₂ hℓ hw
  obtain ⟨e₂⟩ := nonempty_clasp i hs ht hac h₂
  obtain ⟨c₁⟩ := nonempty_circle hds hdt (t := 1) (t₁ := 0) (t₂ := 2) rfl rfl hμ hℓ
  obtain ⟨c₂⟩ := nonempty_circle hds hdt (t := -3) (t₁ := -4) (t₂ := -2) rfl rfl hμ hℓ
  exact ⟨e₁.trans ((H.mapHomotopyEquiv e₂).trans (.ofIso
    ((H.mapHomologicalComplex (ComplexShape.up ℤ)).mapBiprod _ _ ≪≫ biprod.mapIso
      ((singleMapHomologicalComplex H _ 0).app _ ≪≫ (single _ _ 0).mapIso c₁)
      ((singleMapHomologicalComplex H _ 2).app _ ≪≫ (single _ _ 2).mapIso c₂))))⟩

end FurtherTheory.LinkValues

end
