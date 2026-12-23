/-
The differentials of Rickard complexes between two uprights labelled `1` at parameter zero.
-/
import Canon.FoamCategories.Sl2.CrossingComplex
import Canon.Lemmas.FoamCategories.Sl2.RickardSaddle

/-!
# Crossings at parameter zero

The quotient by the parameter keeps representatives, so the differentials of the Rickard
complexes between two uprights labelled `1` become the zip and the unzip foam between the
identity web and the I-shaped web.

* `FoamCat.Sl2.rep_toZero`: the quotient keeps representatives.
* `FoamCat.Sl2.exists_crossing_cup`, `FoamCat.Sl2.exists_crossing_cap`: the differentials in
  foams, between the webs of a crossing.
* `FoamCat.Sl2.exists_imageZero_rep`: passing to parameter zero and to given labels.
-/

open CategoryTheory Bicategory PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {N : ℕ} {lam : Fin (m - 1) → ℤ} {i : Fin (m - 1)}

/-- The quotient by the parameter keeps the class of a span of foams. -/
theorem toZero_map₂_cell {a b : FoamDiagrams m} (f g : a ⟶ b) {ρ : Cell m}
    (hm : ρ ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod a.as f.1 g.1) :
    (FoamDiagrams.toZero m).map₂ (cell f g ρ hm) =
      cell ((FoamDiagrams.toZero m).map f) ((FoamDiagrams.toZero m).map g) ρ hm :=
  (substFunctor_map₂_cell (Gen.toCell m) (Gen.toCell_mem_cells m) (toCell_subst_mem_ideal m)
    f g hm).trans (cell_congr (subst_ι_self ρ))

/-- The quotient by the parameter keeps the class of a span of shifted foams. -/
theorem toZeroShifted_map₂_cell {a b : Shifted (FoamDiagrams m)} {f g : a ⟶ b} (η : f ⟶ g)
    {ρ : Cell m} (h : ∃ hm, η.1 = cell f.1 g.1 ρ hm) :
    ∃ hm, ((FoamDiagrams.toZeroShifted m).map₂ η).1 =
      cell ((FoamDiagrams.toZeroShifted m).map f).1 ((FoamDiagrams.toZeroShifted m).map g).1 ρ
        hm := by
  obtain ⟨hm, e⟩ := h
  exact ⟨hm, (congrArg ((FoamDiagrams.toZero m).map₂ ·) e).trans (toZero_map₂_cell _ _ hm)⟩

/-- An extension to formal sums of a pseudofunctor that keeps spans keeps a representative. -/
theorem rep_formalSumsPseudofunctor
    {F : Pseudofunctor (Shifted (FoamDiagrams m)) (Shifted (FoamZeroDiagrams m))}
    (h : ∀ {a b : Shifted (FoamDiagrams m)} {f g : a ⟶ b} (η θ : f ⟶ g),
      F.map₂ (η + θ) = F.map₂ η + F.map₂ θ)
    (hF : ∀ {a b : Shifted (FoamDiagrams m)} {f g : a ⟶ b} (η : f ⟶ g) {ρ : Cell m},
      (∃ hm, η.1 = cell f.1 g.1 ρ hm) →
        ∃ hm, (F.map₂ η).1 = cell (F.map f).1 (F.map g).1 ρ hm)
    {x y : Foam m} {M M' : x ⟶ y} {A : M ⟶ M'} {c : Cell m} (hA : Rep A fun _ _ => c) :
    Rep ((formalSumsPseudofunctor F h).map₂ A) fun _ _ => c :=
  fun p q => hF (A p q) (hA p q)

/-- The quotient by the parameter keeps representatives. -/
theorem rep_toZero {x y : Foam m} {M M' : x ⟶ y} {A : M ⟶ M'} {c : Cell m}
    (h : Rep A fun _ _ => c) : Rep ((Foam.toZero m).map₂ A) fun _ _ => c :=
  rep_formalSumsPseudofunctor (F := FoamDiagrams.toZeroShifted m)
    (fun η θ => Subtype.ext (FoamDiagrams.toZero_map₂_add m η.1 θ.1))
    (fun η => toZeroShifted_map₂_cell η) h

/-- Morphisms to and from webs with the same words and shifts. -/
theorem exists_rep_of_eq {x y : Shifted (FoamDiagrams m)}
    {X X' : (FormalSums.of x : FormalSums (Shifted (FoamDiagrams m))) ⟶ FormalSums.of y}
    {f f' g g' : x ⟶ y}
    {A : X ⟶ X'} {ρ : PUnit → PUnit → Cell m}
    (hf : f.1.1 = f'.1.1 ∧ f.2 = f'.2) (hg : g.1.1 = g'.1.1 ∧ g.2 = g'.2)
    (p : X ≅ (Mat_.embedding _).obj f) (q : X' ≅ (Mat_.embedding _).obj g)
    (h : Rep (p.inv ≫ A ≫ q.hom) ρ) :
    ∃ (p' : X ≅ (Mat_.embedding _).obj f') (q' : X' ≅ (Mat_.embedding _).obj g'),
      Rep (p'.inv ≫ A ≫ q'.hom) ρ := by
  obtain rfl : f = f' := Shifted.Hom.ext (Subtype.ext hf.1) hf.2
  obtain rfl : g = g' := Shifted.Hom.ext (Subtype.ext hg.1) hg.2
  exact ⟨p, q, h⟩

variable {e : ℤˣ} {a b : ℕ}

/-- **The differential of `T_i` at two uprights labelled `1`**, between the webs of a crossing. -/
theorem exists_crossing_cup (he : e = -1) (ha : a = 0) (hb : b = 0)
    (hab : (e : ℤ) * slCoroot m i lam = (b : ℤ) - a) {t t' : ℤ}
    (ht : t - t' = ((QuantumGroup.glCartan m).d i : ℤ)) (ht₀ : t = 0) (ht₁ : t' = -1)
    {ℓ : Labels m} (hℓ : ofWeight N (lam ∘ Fin.rev) = some ℓ) {j : Fin (m - 1)} (hj : i.rev = j)
    (h11 : BothOne ℓ j)
    (φ : blockTerm e hab t ⟶ blockTerm e (succ_sub_succ (slCoroot m) hab) t')
    (hφ : φ = (cupHom ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) (QuantumGroup.glCartan m)
      (fun _ _ => rfl) (fun j => by simp [slQ]) slQ_isWeightedHomogeneous hab t t' ht :))
    (h₀ : wordAct Rung.act [] (ofWeight N (lam ∘ Fin.rev)) =
      ofWeight N ((lam - slCoroot m i lam • slRoot m i) ∘ Fin.rev))
    (h₁ : wordAct Rung.act (iWord ((1, j) : Step m)) (ofWeight N (lam ∘ Fin.rev)) =
      ofWeight N ((lam - slCoroot m i lam • slRoot m i) ∘ Fin.rev)) :
    ∃ (p : (foamation N).1.map (blockTerm e hab t) ≅ Foam.web [] 0 h₀)
      (q : (foamation N).1.map (blockTerm e (succ_sub_succ (slCoroot m) hab) t') ≅
        Foam.web (iWord ((1, j) : Step m)) (-1) h₁),
      Rep (p.inv ≫ (foamation N).1.map₂ φ ≫ q.hom)
        fun _ _ => foamCell (ofWeight N (lam ∘ Fin.rev)) [] (.create (downStep j)) [] := by
  subst he ha hb hj
  obtain ⟨p, q, h⟩ := exists_saddle_cupHom N ht hab hℓ h11 φ hφ
  refine exists_rep_of_eq ⟨?_, ?_⟩ ⟨?_, ?_⟩ p q h
  · simp; rfl
  · show _ + t = (0 : ℤ)
    simp [KacMoody.divShift, twoBlock, ht₀]
  · simp [iWord, Step.down, Step.reverse]; rfl
  · show _ + t' = (-1 : ℤ)
    simp [KacMoody.divShift, twoBlock, ht₁]

/-- **The differential of `T_i⁻¹` at two uprights labelled `1`**, between the webs of a
crossing. -/
theorem exists_crossing_cap (he : e = -1) (ha : a = 0) (hb : b = 0)
    (hab : (e : ℤ) * slCoroot m i lam = (b : ℤ) - a) {t t' : ℤ}
    (ht : t - t' = ((QuantumGroup.glCartan m).d i : ℤ)) (ht₀ : t = 1) (ht₁ : t' = 0)
    {ℓ : Labels m} (hℓ : ofWeight N (lam ∘ Fin.rev) = some ℓ) {j : Fin (m - 1)} (hj : i.rev = j)
    (h11 : BothOne ℓ j)
    (φ : blockTerm e (succ_sub_succ (slCoroot m) hab) t ⟶ blockTerm e hab t')
    (hφ : φ = (capHom ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) (QuantumGroup.glCartan m)
      (fun _ _ => rfl) (fun j => by simp [slQ]) slQ_isWeightedHomogeneous hab t t' ht :))
    (h₁ : wordAct Rung.act (iWord ((-1, j) : Step m)) (ofWeight N (lam ∘ Fin.rev)) =
      ofWeight N ((lam - slCoroot m i lam • slRoot m i) ∘ Fin.rev))
    (h₀ : wordAct Rung.act [] (ofWeight N (lam ∘ Fin.rev)) =
      ofWeight N ((lam - slCoroot m i lam • slRoot m i) ∘ Fin.rev)) :
    ∃ (q : (foamation N).1.map (blockTerm e (succ_sub_succ (slCoroot m) hab) t) ≅
        Foam.web (iWord ((-1, j) : Step m)) 1 h₁)
      (p : (foamation N).1.map (blockTerm e hab t') ≅ Foam.web [] 0 h₀),
      Rep (q.inv ≫ (foamation N).1.map₂ φ ≫ p.hom)
        fun _ _ => foamCell (ofWeight N (lam ∘ Fin.rev)) [] (.annihilate (downStep j)) [] := by
  subst he ha hb hj
  obtain ⟨q, p, h⟩ := exists_saddle_capHom N ht hab hℓ h11 φ hφ
  refine exists_rep_of_eq ⟨?_, ?_⟩ ⟨?_, ?_⟩ q p h
  · simp [iWord, Step.down, Step.reverse]; rfl
  · show _ + t = (1 : ℤ)
    simp [KacMoody.divShift, twoBlock, ht₀]
  · simp; rfl
  · show _ + t' = (0 : ℤ)
    simp [KacMoody.divShift, twoBlock, ht₁]

/-- The value of a functor on a morphism between the targets of two isomorphisms. -/
theorem map_conj {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {X X' W W' : A} (p : X ≅ W)
    (φ : X ⟶ X') (q : X' ≅ W') :
    F.map (p.inv ≫ φ ≫ q.hom) = (F.mapIso p).inv ≫ F.map φ ≫ (F.mapIso q).hom := by
  simp

/-- **Passing to parameter zero and to given labels.** -/
theorem exists_imageZero_rep {mu : Fin (m - 1) → ℤ} {x y : Option (Labels m)}
    (hx : ofWeight N (lam ∘ Fin.rev) = x) (hy : ofWeight N (mu ∘ Fin.rev) = y)
    {u v : List (Rung m)} {s s' : ℤ} (hu : wordAct Rung.act u x = y)
    (hv : wordAct Rung.act v x = y) {X X' : UdotSl.obj m lam ⟶ UdotSl.obj m mu} (φ : X ⟶ X')
    (ρ : Option (Labels m) → Cell m)
    (h : ∀ hu' hv', ∃ (p : (foamation N).1.map X ≅
          (Foam.web u s hu' : Foam.obj m (ofWeight N (lam ∘ Fin.rev)) ⟶
            Foam.obj m (ofWeight N (mu ∘ Fin.rev))))
        (q : (foamation N).1.map X' ≅ Foam.web v s' hv'),
      Rep (p.inv ≫ (foamation N).1.map₂ φ ≫ q.hom) fun _ _ => ρ (ofWeight N (lam ∘ Fin.rev))) :
    ∃ (p : (imageZero N lam mu hx hy).obj X ≅ FoamZero.web u s hu)
      (q : (imageZero N lam mu hx hy).obj X' ≅ FoamZero.web v s' hv),
      Rep (p.inv ≫ (imageZero N lam mu hx hy).map φ ≫ q.hom) fun _ _ => ρ x := by
  subst hx hy
  obtain ⟨p, q, hr⟩ := h hu hv
  let F := (Foam.toZero m).mapFunctor (Foam.obj m (ofWeight N (lam ∘ Fin.rev)))
    (Foam.obj m (ofWeight N (mu ∘ Fin.rev)))
  exact ⟨F.mapIso p, F.mapIso q, (congrArg (fun A => Rep A _) (map_conj F p _ q)).mp (rep_toZero hr)⟩

end FoamCat.Sl2
