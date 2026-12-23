/-
Values of 2-functors from categorified quantum sl_m to foams on words and generating diagrams.
-/
import Canon.Lemmas.FurtherTheory.Bicategory.EqualImages
import Canon.FoamCategories.Sl2.SkewHoweRepresentation

/-!
# Values on words and generating diagrams

* `FurtherTheory.AreImages`, `FurtherTheory.HasImages`: a 2-functor from `U̇_Q(sl_m)` to foams sends
  words to given ladders and generating diagrams to given foams.
* `FurtherTheory.hasFoamationValues_iff`: the values of the foamation in these terms.
* `FurtherTheory.HasImages.rescale`: signs for the letters of words change those of the foams.
-/

open CategoryTheory Bicategory PresentedBicategory FoamCat FoamCat.Sl2

noncomputable section

namespace FurtherTheory

variable {m : ℕ}

/-- A diagram between equal 1-morphisms. -/
theorem diagram_comp_eqToHom {a b : UdotSl ℤ m} {F F' G G' : a ⟶ b} (hF : F = F') (hG : G = G')
    (γ : SlCell m) :
    UdotSl.diagram γ F G ≫ eqToHom hG = eqToHom hF ≫ UdotSl.diagram γ F' G' := by
  subst hF hG
  simp

section Signs

/-- The opposite of a constant matrix. -/
theorem sumMatrix_neg {B C : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
    [Neg C] {a b : Shifted B} {φ : ∀ f g : a.as ⟶ b.as, C → (f ⟶ g)}
    (hφ : ∀ f g γ, φ f g (-γ) = -φ f g γ) (γ : C) (F G : Mat_ (Shifted.Hom a b)) :
    sumMatrix φ (-γ) F G = -sumMatrix φ γ F G := by
  funext p q
  have e := hφ (F.X p).1 (G.X q).1 γ
  by_cases h : φ (F.X p).1 (G.X q).1 γ ∈
      Grading.deg (F.X p).1 (G.X q).1 ((F.X p).2 - (G.X q).2)
  · have h' := neg_mem h
    rw [← e] at h'
    exact (dif_pos h').trans ((Subtype.ext e).trans (congrArg Neg.neg (dif_pos h)).symm)
  · have h' : φ (F.X p).1 (G.X q).1 (-γ) ∉
        Grading.deg (F.X p).1 (G.X q).1 ((F.X p).2 - (G.X q).2) := by
      rw [e]
      exact fun h' => h (neg_mem_iff.1 h')
    have e₀ : sumMatrix φ γ F G p q = 0 := dif_neg h
    have e₁ : sumMatrix φ (-γ) F G p q = 0 := dif_neg h'
    exact e₁.trans (neg_zero.symm.trans (congrArg Neg.neg e₀.symm))

/-- The opposite of a matrix of foams. -/
theorem matrix_neg {a b : Foam m} (ρ : Cell m) (F G : a ⟶ b) :
    Foam.matrix (-ρ) F G = -Foam.matrix ρ F G := by
  refine sumMatrix_neg (B := FoamDiagrams m) (fun f g ρ => ?_) ρ F G
  unfold FoamDiagrams.foam
  split_ifs with h h' h'
  · rfl
  · exact absurd (neg_mem_iff.1 h) h'
  · exact absurd (neg_mem h') h
  · exact neg_zero.symm

/-- A sign before a matrix of foams. -/
theorem matrix_smul {a b : Foam m} (s : ℤˣ) (ρ : Cell m) (F G : a ⟶ b) :
    Foam.matrix ((s : ℤ) • ρ) F G = s • Foam.matrix ρ F G := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [matrix_neg]

/-- The opposite of a diagram. -/
theorem diagram_neg {a b : UdotSl ℤ m} (γ : SlCell m) (F G : a ⟶ b) :
    UdotSl.diagram (-γ) F G = -UdotSl.diagram γ F G := by
  have h : SlDiagrams.matrix (-γ) F.X G.X = -SlDiagrams.matrix γ F.X G.X := by
    refine sumMatrix_neg (B := SlDiagrams ℤ m) (fun f g γ => ?_) γ F.X G.X
    unfold SlDiagrams.diagram KacMoody.Presented.cellOf
    split_ifs with h h' h'
    · rfl
    · exact absurd (neg_mem_iff.1 h) h'
    · exact absurd (neg_mem h') h
    · exact neg_zero.symm
  refine Idempotents.Karoubi.Hom.ext ?_
  change F.p ≫ SlDiagrams.matrix (-γ) F.X G.X ≫ G.p = -(F.p ≫ SlDiagrams.matrix γ F.X G.X ≫ G.p)
  rw [h, Preadditive.neg_comp, Preadditive.comp_neg]

end Signs

/-- The isomorphisms `ι` of the images of words with the ladders `lad` respect identities and
composition, and with them each generating diagram `g` goes to the foam `gen g`. -/
structure AreImages (Φ : Pseudofunctor (UdotSl ℤ m) (Foam m))
    (lad : List (KacMoody.Letter (Fin (m - 1))) → List (Rung m)) (gen : SlGen m → Cell m)
    (ι : ∀ (w : List (KacMoody.Letter (Fin (m - 1)))) (lam mu : Fin (m - 1) → ℤ)
      (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ),
      Φ.map (UdotSl.word w lam mu hw t) ≅
        Foam.ladderSum (Φ.obj (UdotSl.obj m lam)) (Φ.obj (UdotSl.obj m mu)) (lad w) t) :
    Prop where
  /-- The empty word goes to the identity. -/
  id : ∀ lam, (ι [] lam lam rfl 0).inv ≫
      Φ.map₂ (UdotSl.diagram 1 (UdotSl.word [] lam lam rfl 0) (𝟙 (UdotSl.obj m lam))) ≫
        (Φ.mapId (UdotSl.obj m lam)).hom =
    Foam.matrix 1 (Foam.ladderSum _ _ (lad []) 0) (𝟙 (Φ.obj (UdotSl.obj m lam)))
  /-- A composite of words goes to the composite of their ladders. -/
  comp : ∀ w v lam mu nu (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu)
      (hv : wordAct (KacMoody.act (slRoot m)) v mu = nu) (s t : ℤ),
    (ι (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t)).inv ≫
      Φ.map₂ (UdotSl.diagram 1 (UdotSl.word (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t))
        (UdotSl.word w lam mu hw s ≫ UdotSl.word v mu nu hv t)) ≫
      (Φ.mapComp (UdotSl.word w lam mu hw s) (UdotSl.word v mu nu hv t)).hom ≫
        (ι w lam mu hw s).hom ▷ Φ.map (UdotSl.word v mu nu hv t) ≫
          Foam.ladderSum (Φ.obj (UdotSl.obj m lam)) (Φ.obj (UdotSl.obj m mu)) (lad w) s ◁
            (ι v mu nu hv t).hom =
      Foam.matrix 1 (Foam.ladderSum _ _ (lad (v ++ w)) (s + t))
        (Foam.ladderSum _ _ (lad w) s ≫ Foam.ladderSum _ _ (lad v) t)
  /-- A generating diagram goes to its foam. -/
  diagram : ∀ (g : SlGen m) (mu : Fin (m - 1) → ℤ)
      (hd : wordAct (KacMoody.act (slRoot m)) (g.dom KacMoody.leftDom)
        (g.reg KacMoody.leftReg) = mu)
      (hc : wordAct (KacMoody.act (slRoot m)) (g.cod KacMoody.leftCod)
        (g.reg KacMoody.leftReg) = mu) (s t : ℤ),
    s - t = g.deg (QuantumGroup.glCartan m) (slCoroot m)
        (KacMoody.leftDeg (QuantumGroup.glCartan m) (slCoroot m)) →
    (ι (g.dom KacMoody.leftDom) (g.reg KacMoody.leftReg) mu hd s).inv ≫
        Φ.map₂ (UdotSl.diagram (FreeAlgebra.ι ℤ ([], g, [])) (UdotSl.word _ _ mu hd s)
          (UdotSl.word _ _ mu hc t)) ≫
        (ι (g.cod KacMoody.leftCod) (g.reg KacMoody.leftReg) mu hc t).hom =
      Foam.matrix (gen g) _ _

/-- The values of a 2-functor on words and generating diagrams, where `lad` gives the ladders of the
words and `gen` the foams of the generating diagrams. -/
def HasImages (Φ : Pseudofunctor (UdotSl ℤ m) (Foam m))
    (lad : List (KacMoody.Letter (Fin (m - 1))) → List (Rung m)) (gen : SlGen m → Cell m) : Prop :=
  ∃ ι, AreImages Φ lad gen ι

variable {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)}
  {lad : List (KacMoody.Letter (Fin (m - 1))) → List (Rung m)} {gen : SlGen m → Cell m}

/-- A sign before a diagram is one before its foam. -/
theorem sign_conj (hadd : ∀ {a b : UdotSl ℤ m} {f g : a ⟶ b} (η θ : f ⟶ g),
    Φ.map₂ (η + θ) = Φ.map₂ η + Φ.map₂ θ) {a b : UdotSl ℤ m} {F G : a ⟶ b} {γ : SlCell m}
    {ρ : Cell m} {X Y : Φ.obj a ⟶ Φ.obj b} {L : Φ.map F ≅ X} {L' : Φ.map G ≅ Y}
    (h : L.inv ≫ Φ.map₂ (UdotSl.diagram γ F G) ≫ L'.hom = Foam.matrix ρ X Y) (s : ℤˣ) :
    L.inv ≫ Φ.map₂ (UdotSl.diagram ((s : ℤ) • γ) F G) ≫ L'.hom =
      Foam.matrix ((s : ℤ) • ρ) X Y := by
  have hneg : ∀ η : F ⟶ G, Φ.map₂ (-η) = -Φ.map₂ η := map_neg (AddMonoidHom.mk' Φ.map₂ hadd)
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa only [Units.val_one, one_smul] using h
  · simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, diagram_neg, matrix_neg, hneg, ← h,
      Preadditive.neg_comp, Preadditive.comp_neg]

section Source

/-- The foam of a generating diagram over the labels `y` of its right region, with the sign between
the diagram and the one for which the foam is drawn. -/
def sourceFoam (front : Bool) (g : SlGen m) (y : Option (Labels m)) : Cell m :=
  (sourceSign front g : ℤ) • drawnFoam front g y

/-- Coherent isomorphisms of the images of words, with the foams of the library's diagrams. -/
theorem areImages_iff {front : Bool} {N : ℕ} {ι : WordImages front Φ}
    (hadd : ∀ {a b : UdotSl ℤ m} {f g : a ⟶ b} (η θ : f ⟶ g), Φ.map₂ (η + θ) = Φ.map₂ η + Φ.map₂ θ) :
    ι.IsCoherent N ↔ AreImages Φ (ladderOf front) (fun g =>
      sourceFoam front g (ofWeight N (weightFrom front (g.reg KacMoody.leftReg)))) ι := by
  have hs (s : ℤˣ) {M : Type _} [AddCommGroup M] (x : M) : (s : ℤ) • (s : ℤ) • x = x := by
    rw [smul_smul, Int.units_coe_mul_self, one_smul]
  refine ⟨fun h => ⟨h.1, h.2.1, fun g mu hd hc s t hst => ?_⟩,
    fun h => ⟨h.id, h.comp, fun g mu hd hc s t hst => ?_⟩⟩
  · have e := sign_conj hadd (h.2.2 g mu hd hc s t hst) (sourceSign front g)
    rwa [hs] at e
  · have e := sign_conj hadd (h.diagram g mu hd hc s t hst) (sourceSign front g)
    simp only [sourceFoam, hs] at e
    exact e

/-- **The values of the foamation as values on words and generating diagrams.** -/
theorem hasFoamationValues_iff {front : Bool} {N : ℕ} : HasFoamationValues front N Φ ↔
    (∀ lam, Φ.obj (UdotSl.obj m lam) = Foam.obj m (ofWeight N (weightFrom front lam))) ∧
    (∀ {a b : UdotSl ℤ m} {f g : a ⟶ b} (η θ : f ⟶ g), Φ.map₂ (η + θ) = Φ.map₂ η + Φ.map₂ θ) ∧
    HasImages Φ (ladderOf front) fun g =>
      sourceFoam front g (ofWeight N (weightFrom front (g.reg KacMoody.leftReg))) :=
  ⟨fun h => ⟨h.obj_eq, h.map₂_add, h.images.imp fun _ => (areImages_iff h.map₂_add).1⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.imp fun _ => (areImages_iff h.2.1).2⟩⟩

end Source

/-- The product of the signs of the letters of a word. -/
def wordSign (c : KacMoody.Letter (Fin (m - 1)) → (Fin (m - 1) → ℤ) → ℤˣ) :
    List (KacMoody.Letter (Fin (m - 1))) → (Fin (m - 1) → ℤ) → ℤˣ
  | [], _ => 1
  | l :: w, lam => c l (wordAct (KacMoody.act (slRoot m)) w lam) * wordSign c w lam

/-- The sign of a composite of words. -/
theorem wordSign_append (c : KacMoody.Letter (Fin (m - 1)) → (Fin (m - 1) → ℤ) → ℤˣ)
    (v w : List (KacMoody.Letter (Fin (m - 1)))) (lam : Fin (m - 1) → ℤ) :
    wordSign c (v ++ w) lam =
      wordSign c v (wordAct (KacMoody.act (slRoot m)) w lam) * wordSign c w lam := by
  induction v with
  | nil => simp [wordSign]
  | cons l v ih => simp [wordSign, ih, wordAct_append, mul_assoc]

/-- The sign that the signs of the letters give a generating diagram. -/
def genSign (c : KacMoody.Letter (Fin (m - 1)) → (Fin (m - 1) → ℤ) → ℤˣ) (g : SlGen m) : ℤˣ :=
  wordSign c (g.dom KacMoody.leftDom) (g.reg KacMoody.leftReg) *
    wordSign c (g.cod KacMoody.leftCod) (g.reg KacMoody.leftReg)

/-- **A sign for every letter changes the signs of the generators.** -/
theorem HasImages.rescale (h : HasImages Φ lad gen)
    (c : KacMoody.Letter (Fin (m - 1)) → (Fin (m - 1) → ℤ) → ℤˣ) :
    HasImages Φ lad fun g => (genSign c g : ℤ) • gen g := by
  obtain ⟨ι, h₁, h₂, h₃⟩ := h
  refine ⟨fun w lam mu hw t => wordSign c w lam • ι w lam mu hw t, fun lam => ?_, ?_, ?_⟩
  · dsimp only [wordSign]
    rw [one_smul_iso]
    exact h₁ lam
  · intro w v lam mu nu hw hv s t
    dsimp only
    rw [wordSign_append, hw, smul_iso_comp]
    exact h₂ w v lam mu nu hw hv s t
  · intro g mu hd hc s t hst
    dsimp only
    rw [smul_iso_conj, h₃ g mu hd hc s t hst]
    exact (matrix_smul _ _ _ _).symm

end FurtherTheory
