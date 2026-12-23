/-
Recognition of nondegenerate braided fusion 2-categories by their sylleptic centre.
-/
import Canon.HigherFusion.FusionTwo.Nondegenerate
import Canon.Lemmas.HigherFusion.CentreNondegenerate.CompatibleHoms
import Canon.Lemmas.HigherFusion.CentreNondegenerate.Copies
import Canon.Lemmas.HigherFusion.CentreNondegenerate.SumsOfUnit
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Coordinates

/-!
# Recognition of trivial centres

A linear bicategory in which every object is a finite sum of copies of one object, all such sums
exist and the endomorphisms of that object are sums of identities is the 2-category of 2-vector
spaces. So a braided fusion 2-category is nondegenerate when its sylleptic centre has these
properties at the unit.

## Main results

* `HigherFusion.CentreNondegenerate.exists_isLinearBiequivalence_twoVect`: recognition of 2-vector
  spaces.
* `HigherFusion.CentreNondegenerate.isNondegenerate_of_reach`: recognition of trivial centres.
-/

universe z w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory

noncomputable section

namespace HigherFusion.CentreNondegenerate

section

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- Whiskering on the right with an equivalence is faithful. -/
theorem eq_of_whiskerRight_eq {f g : a ⟶ b} {h : b ⟶ c} {h' : c ⟶ b} (i : 𝟙 b ≅ h ≫ h')
    {α β : f ⟶ g} (H : α ▷ h = β ▷ h) : α = β := by
  have H₁ : α ▷ (h ≫ h') = β ▷ (h ≫ h') := by
    simp only [whiskerRight_comp, H]
  have H₂ : α ▷ 𝟙 b = β ▷ 𝟙 b := by
    rw [← cancel_mono (g ◁ i.hom), ← whisker_exchange, ← whisker_exchange, H₁]
  simpa using H₂

/-- Whiskering on the left with an equivalence is faithful. -/
theorem eq_of_whiskerLeft_eq {f g : b ⟶ c} {h : a ⟶ b} {h' : b ⟶ a} (i : h' ≫ h ≅ 𝟙 b)
    {α β : f ⟶ g} (H : h ◁ α = h ◁ β) : α = β := by
  have H₁ : (h' ≫ h) ◁ α = (h' ≫ h) ◁ β := by
    simp only [comp_whiskerLeft, H]
  have H₂ : 𝟙 b ◁ α = 𝟙 b ◁ β := by
    rw [← cancel_epi (i.hom ▷ f), ← whisker_exchange, ← whisker_exchange, H₁]
  simpa using H₂

/-- Equivalences compose. -/
theorem nonempty_equivalence_comp {p : a ⟶ b} {p' : b ⟶ a} {q : b ⟶ c} {q' : c ⟶ b}
    (i₁ : 𝟙 a ≅ p ≫ p') (j₁ : p' ≫ p ≅ 𝟙 b) (i₂ : 𝟙 b ≅ q ≫ q') (j₂ : q' ≫ q ≅ 𝟙 c) :
    Nonempty (Bicategory.Equivalence a c) :=
  ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := p ≫ q) (g := q' ≫ p')
    (i₁ ≪≫ whiskerLeftIso p ((λ_ p').symm ≪≫ whiskerRightIso i₂ p' ≪≫ α_ q q' p') ≪≫
      (α_ p q (q' ≫ p')).symm)
    (α_ q' p' (p ≫ q) ≪≫
      whiskerLeftIso q' ((α_ p' p q).symm ≪≫ whiskerRightIso j₁ q ≪≫ λ_ q) ≪≫ j₂)⟩

end

section

variable {k : Type z} [Field k] {A B : GradedTwoVect k PUnit.{1}} [Subsingleton A.ι]
  [Subsingleton B.ι]

/-- The 2-morphism between 1-morphisms of lines all of whose entries are one. -/
private def allOnes (f g : A ⟶ B) : f ⟶ g :=
  ⟨fun _ _ => 1, by intro b c; simp [eq_iff_true_of_subsingleton]⟩

private theorem allOnes_comp (f g : A ⟶ B) (hf : ∀ b b' : GradedTwoVect.Hom.basis f, b = b')
    (c₀ : GradedTwoVect.Hom.basis g) (hg : ∀ c, c = c₀) :
    allOnes f g ≫ allOnes g f = 𝟙 f := by
  refine Subtype.ext (funext fun b => funext fun b' => ?_)
  change Finset.sum (@Finset.univ _ (GradedTwoVect.Hom.fintype g)) (fun _ => (1 : k) * 1) =
    @ite k (b = b') (_) 1 0
  refine Eq.trans ?_ (if_pos (hf b b')).symm
  exact (Finset.sum_eq_single c₀ (fun c _ h => absurd (hg c) h)
    fun h => (h (@Finset.mem_univ _ (_) _)).elim).trans (mul_one 1)

/-- Two 1-morphisms of lines with one basis element each are isomorphic. -/
private theorem nonempty_iso_of_basis (f g : A ⟶ B) (b₀ : GradedTwoVect.Hom.basis f)
    (hf : ∀ b, b = b₀) (c₀ : GradedTwoVect.Hom.basis g) (hg : ∀ c, c = c₀) :
    Nonempty (f ≅ g) :=
  ⟨⟨allOnes f g, allOnes g f,
    allOnes_comp f g (fun b b' => (hf b).trans (hf b').symm) c₀ hg,
    allOnes_comp g f (fun c c' => (hg c).trans (hg c').symm) b₀ hf⟩⟩

end

/-- Every line is equivalent to the unit. -/
theorem nonempty_equivalence_unitObj {k : Type z} [Field k] (A : GradedTwoVect k PUnit.{1})
    (hA : Nonempty (Unique A.ι)) :
    Nonempty (Bicategory.Equivalence (GradedTwoVect.unitObj k PUnit.{1}) A) := by
  obtain ⟨hA⟩ := hA
  have hU : Unique (GradedTwoVect.unitObj k PUnit.{1}).ι := inferInstanceAs (Unique PUnit.{1})
  let f : GradedTwoVect.unitObj k PUnit.{1} ⟶ A :=
    { basis := PUnit.{1}
      fintype := inferInstanceAs (Fintype PUnit.{1})
      src := fun _ => hU.default
      tgt := fun _ => hA.default
      deg_tgt := fun _ => Subsingleton.elim _ _ }
  let g : A ⟶ GradedTwoVect.unitObj k PUnit.{1} :=
    { basis := PUnit.{1}
      fintype := inferInstanceAs (Fintype PUnit.{1})
      src := fun _ => hA.default
      tgt := fun _ => hU.default
      deg_tgt := fun _ => Subsingleton.elim _ _ }
  obtain ⟨η⟩ := nonempty_iso_of_basis (𝟙 (GradedTwoVect.unitObj k PUnit.{1})) (f ≫ g)
    hU.default hU.uniq ⟨(PUnit.unit, PUnit.unit), Subsingleton.elim _ _⟩ (fun _ => rfl)
  obtain ⟨ε⟩ := nonempty_iso_of_basis (g ≫ f) (𝟙 A)
    ⟨(PUnit.unit, PUnit.unit), Subsingleton.elim _ _⟩ (fun _ => rfl) hA.default hA.uniq
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε⟩

section

variable {k : Type z} [Field k] {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D] {x a : D}

/-- **Recognition of 2-vector spaces.** Let the endomorphisms of `x` be sums of identities, let
every object be a finite sum of copies of `x`, and let all finite sums exist. Then the linear
bicategory is that of 2-vector spaces, with `x` as the line. -/
theorem exists_isLinearBiequivalence_twoVect [∀ a b : D, HasFiniteBiproducts (a ⟶ b)]
    (hX : IsSimpleFamily k fun _ : PUnit.{1} => x)
    (hL : ∀ a : D, ∃ A : GradedTwoVect k PUnit.{1}, Nonempty (Legs (fun _ => x) A a))
    (hn : ∀ n : ℕ, ∃ a : D, Module.finrank k (𝟙 a ⟶ 𝟙 a) = n) :
    ∃ F : D ⥤ᵖ GradedTwoVect k PUnit.{1}, IsLinearBiequivalence k F ∧
      Nonempty (Unique (F.obj x).ι) := by
  classical
  have hc (a : D) : ∃ c : Σ A : GradedTwoVect k PUnit.{1}, Legs (fun _ => x) A a,
      a = x → Nonempty (Unique c.1.ι) := by
    by_cases h : a = x
    · subst h
      exact ⟨⟨_, Legs.member k (fun _ : PUnit.{1} => a) PUnit.unit⟩, fun _ =>
        ⟨inferInstanceAs (Unique Unit)⟩⟩
    · obtain ⟨A, ⟨L⟩⟩ := hL a
      exact ⟨⟨A, L⟩, fun h' => absurd h' h⟩
  choose c hc using hc
  refine ⟨Chart.projectShape (chartFunctor hX c),
    isLinearBiequivalence_coordinates hX c fun B => ?_, hc x rfl⟩
  obtain ⟨a, ha⟩ := hn (Fintype.card B.ι)
  obtain ⟨A, ⟨L⟩⟩ := hL a
  exact ⟨a, ⟨relabelLegs (Fintype.equivOfCardEq (ha.symm.trans (finrank_end_id (hX.exists_smul ⟨⟩)
    (hX.id_ne_zero ⟨⟩) L))) L⟩⟩

/-- An equivalence with 2-vector spaces that carries `x` to a line has an inverse that carries the
line to `x`. -/
theorem exists_inverse_twoVect {F : D ⥤ᵖ GradedTwoVect k PUnit.{1}}
    (hF : IsLinearBiequivalence k F) (hx : Nonempty (Unique (F.obj x).ι)) :
    ∃ I : GradedTwoVect k PUnit.{1} ⥤ᵖ D, IsLinearBiequivalence k I ∧
      Nonempty (Bicategory.Equivalence (I.obj (GradedTwoVect.unitObj k PUnit.{1})) x) := by
  obtain ⟨⟨hF₁, hF₂⟩, I, hI₁, hI₂⟩ := hF
  have hI : I.IsEquivalence := ⟨F, hI₂, hI₁⟩
  obtain ⟨e, he⟩ := hI₁
  obtain ⟨d, hd⟩ := hI₂
  obtain ⟨η, n, hn, hη⟩ : ∃ (η : ∀ A : GradedTwoVect k PUnit.{1}, A ⟶ F.obj (I.obj A))
      (n : ∀ (A B : GradedTwoVect k PUnit.{1}) (f : A ⟶ B),
        f ≫ η B ≅ η A ≫ F.map (I.map f)),
      (∀ (A B : GradedTwoVect k PUnit.{1}) (f g : A ⟶ B) (θ : f ⟶ g),
        θ ▷ η B ≫ (n A B g).hom = (n A B f).hom ≫ η A ◁ F.map₂ (I.map₂ θ)) ∧
      ∀ A, ∃ η' : F.obj (I.obj A) ⟶ A, Nonempty (η' ≫ η A ≅ 𝟙 (F.obj (I.obj A))) := by
    refine ⟨fun A => e.app A, fun _ _ f => e.naturality f,
      fun _ _ _ _ θ => e.naturality_naturality θ, fun A => ?_⟩
    first
      | obtain ⟨E, hE⟩ := he A
        exact ⟨E.inv, ⟨eqToIso (congrArg (fun t => E.inv ≫ t) hE.symm) ≪≫ E.counit⟩⟩
      | obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := he A
        exact ⟨g, ⟨by first | exact j | exact j.symm | exact i | exact i.symm⟩⟩
      | obtain ⟨e', ⟨i⟩, ⟨j⟩⟩ := he
        exact ⟨e'.app A, ⟨⟨j.hom.as.app A, j.inv.as.app A,
          (congrArg (fun m => m.as.app A) j.hom_inv_id :),
          (congrArg (fun m => m.as.app A) j.inv_hom_id :)⟩⟩⟩
  obtain ⟨ζ, m, hm, hζ⟩ : ∃ (ζ : ∀ a : D, a ⟶ I.obj (F.obj a))
      (m : ∀ (a b : D) (f : a ⟶ b), f ≫ ζ b ≅ ζ a ≫ I.map (F.map f)),
      (∀ (a b : D) (f g : a ⟶ b) (θ : f ⟶ g),
        θ ▷ ζ b ≫ (m a b g).hom = (m a b f).hom ≫ ζ a ◁ I.map₂ (F.map₂ θ)) ∧
      ∀ a, ∃ ζ' : I.obj (F.obj a) ⟶ a, Nonempty (𝟙 a ≅ ζ a ≫ ζ') ∧
        Nonempty (ζ' ≫ ζ a ≅ 𝟙 (I.obj (F.obj a))) := by
    refine ⟨fun a => d.app a, fun _ _ f => d.naturality f,
      fun _ _ _ _ θ => d.naturality_naturality θ, fun a => ?_⟩
    first
      | obtain ⟨E, hE⟩ := hd a
        exact ⟨E.inv, ⟨E.unit ≪≫ eqToIso (congrArg (fun t => t ≫ E.inv) hE)⟩,
          ⟨eqToIso (congrArg (fun t => E.inv ≫ t) hE.symm) ≪≫ E.counit⟩⟩
      | obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := hd a
        exact ⟨g, ⟨by first | exact i | exact i.symm | exact j | exact j.symm⟩,
          ⟨by first | exact j | exact j.symm | exact i | exact i.symm⟩⟩
      | obtain ⟨d', ⟨i⟩, ⟨j⟩⟩ := hd
        exact ⟨d'.app a, ⟨⟨i.hom.as.app a, i.inv.as.app a,
          (congrArg (fun m => m.as.app a) i.hom_inv_id :),
          (congrArg (fun m => m.as.app a) i.inv_hom_id :)⟩⟩,
          ⟨⟨j.hom.as.app a, j.inv.as.app a,
          (congrArg (fun m => m.as.app a) j.hom_inv_id :),
          (congrArg (fun m => m.as.app a) j.inv_hom_id :)⟩⟩⟩
  have hfaith {a b : D} {f g : a ⟶ b} {α β : f ⟶ g} (h : F.map₂ α = F.map₂ β) : α = β := by
    obtain ⟨ζ', ⟨i⟩, _⟩ := hζ b
    refine eq_of_whiskerRight_eq i ?_
    rw [← cancel_mono (m a b g).hom, hm, hm, h]
  have hFadd {a b : D} {f g : a ⟶ b} (α β : f ⟶ g) :
      F.map₂ (α + β) = F.map₂ α + F.map₂ β := (hF₁ a b).map_add
  have hFsmul {a b : D} {f g : a ⟶ b} (r : k) (α : f ⟶ g) :
      F.map₂ (r • α) = r • F.map₂ α := (hF₂ a b).map_smul α r
  obtain ⟨_, h₁, h₂, h₃, h₄⟩ : LocallyLinear k (GradedTwoVect k PUnit.{1}) := inferInstance
  have hadd {A B : GradedTwoVect k PUnit.{1}} {f g : A ⟶ B} (θ θ' : f ⟶ g) :
      I.map₂ (θ + θ') = I.map₂ θ + I.map₂ θ' := by
    obtain ⟨η', ⟨i⟩⟩ := hη A
    refine hfaith (eq_of_whiskerLeft_eq i ?_)
    rw [hFadd, ← cancel_epi (n A B f).hom]
    simp only [h₁, h₂, h₃, h₄, Preadditive.comp_add, Preadditive.add_comp, ← hn]
  have hsmul {A B : GradedTwoVect k PUnit.{1}} {f g : A ⟶ B} (r : k) (θ : f ⟶ g) :
      I.map₂ (r • θ) = r • I.map₂ θ := by
    obtain ⟨η', ⟨i⟩⟩ := hη A
    refine hfaith (eq_of_whiskerLeft_eq i ?_)
    rw [hFsmul, ← cancel_epi (n A B f).hom]
    simp only [h₁, h₂, h₃, h₄, Linear.comp_smul, Linear.smul_comp, ← hn]
  refine ⟨I, ⟨⟨fun A B => ⟨hadd _ _⟩, fun A B => ⟨fun θ r => hsmul r θ⟩⟩, hI⟩, ?_⟩
  obtain ⟨l⟩ := nonempty_equivalence_unitObj (F.obj x) hx
  obtain ⟨ζ', ⟨i⟩, ⟨j⟩⟩ := hζ x
  exact nonempty_equivalence_comp
    ((I.mapId _).symm ≪≫ I.map₂Iso l.unit ≪≫ I.mapComp l.hom l.inv)
    ((I.mapComp l.inv l.hom).symm ≪≫ I.map₂Iso l.counit ≪≫ I.mapId _) j.symm i.symm

end

section

variable {M : Type u} [Bicategory.{w, v} M] {MB : MonoidalBicategory M} {k : Type z} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}

/-- **Recognition of trivial centres.** Let `a₀` be the unit object of the sylleptic centre.
The braided fusion 2-category is nondegenerate as soon as every nonzero endomorphism of `a₀`
receives a nonzero 2-morphism from the identity, every nonzero summand of an identity is met by a
1-morphism from `a₀`, and the centre has objects whose identities have endomorphism spaces of every
dimension. -/
theorem isNondegenerate_of_reach [IsAlgClosed k] (hB : IsFusionTwoCategory k MB)
    (a₀ : SyllepticCentre Br) (ha₀ : Supplements.SyllepticCentre.IsUnitObject a₀)
    (h1 : ∀ f : a₀.obj ⟶ a₀.obj, SyllepticCentre.IsCompatible a₀ a₀ f → ¬ IsZero f →
      ∃ η : 𝟙 a₀.obj ⟶ f, η ≠ 0)
    (h2 : ∀ (a : SyllepticCentre Br) (e : a.obj ⟶ a.obj), ¬ IsZero e →
      Nonempty (Retract e (𝟙 a.obj)) →
        ∃ w : a₀.obj ⟶ a.obj, SyllepticCentre.IsCompatible a₀ a w ∧ ¬ IsZero (w ≫ e))
    (h3 : ∀ n : ℕ, ∃ a : SyllepticCentre Br, Module.finrank k (𝟙 a.obj ⟶ 𝟙 a.obj) = n) :
    IsNondegenerate k Br := by
  have := hB.isLinear.toLocallyLinear
  have hF := hB.isFiniteSemisimpleTwoCategory
  have := locallyLinear_syllepticCentre (Br := Br) (k := k)
  have hS (a b : SyllepticCentre Br) : Linear.IsFiniteSemisimple k (a ⟶ b) :=
    isFiniteSemisimple_syllepticCentre hB.isLinear (hF.isFiniteSemisimple _ _)
  have hP (a b : SyllepticCentre Br) : HasFiniteBiproducts (a ⟶ b) :=
    have := (hS a b).1
    inferInstance
  have ha₀' : a₀.obj = MB.tensorUnit.unit := ha₀.1
  have : Simple (𝟙 a₀.obj) := ha₀' ▸ hB.simple_unit
  have hX : IsSimpleFamily k fun _ : PUnit.{1} => a₀ :=
    { isZero_hom := fun h => absurd (Subsingleton.elim _ _) h
      exists_smul := fun _ η => by
        obtain ⟨c, hc⟩ := SemisimpleAbelian.exists_smul_id_of_division k
          (fun f => (eq_or_ne f 0).imp_right (hF.isFiniteSemisimple _ _).isIso_of_ne_zero)
          ((hF.isFiniteSemisimple _ _).2.1 _ _) η.hom
        exact ⟨c, ObjectProperty.hom_ext _ hc⟩
      id_ne_zero := fun _ h => id_nonzero (𝟙 a₀.obj) (congrArg (fun η => η.hom) h)
      decomposition := fun _ f => by
        have := (hF.isFiniteSemisimple a₀.obj a₀.obj).1
        obtain ⟨m, p, b, hp, ⟨hb⟩, ⟨i⟩⟩ := IsPresemisimple.isSemisimpleObject f.obj
        have q (j) : Nonempty (p j ≅ 𝟙 a₀.obj) := by
          have := hp j
          let r : Retract (p j) f.obj := ⟨b.ι j ≫ i.hom, i.inv ≫ b.π j, by simp⟩
          obtain ⟨η, hη⟩ := h1 (p j) (isCompatible_of_retract r f.2) (Simple.not_isZero _)
          have := (hF.isFiniteSemisimple _ _).isIso_of_ne_zero hη
          exact ⟨(asIso η).symm⟩
        let q' := fun j => (q j).some
        refine ⟨⟨m, fun _ => (), fun j => ObjectProperty.homMk ((q' j).inv ≫ b.ι j ≫ i.hom),
          fun j => ObjectProperty.homMk (i.inv ≫ b.π j ≫ (q' j).hom), fun j =>
            ObjectProperty.hom_ext _ ?_, fun j j' hj => ObjectProperty.hom_ext _ ?_,
            ObjectProperty.hom_ext _ ?_⟩⟩
        · change ((q' j).inv ≫ b.ι j ≫ i.hom) ≫ i.inv ≫ b.π j ≫ (q' j).hom = 𝟙 _
          simp
        · change ((q' j).inv ≫ b.ι j ≫ i.hom) ≫ i.inv ≫ b.π j' ≫ (q' j').hom = 0
          simp [reassoc_of% bicone_ι_π_ne b hj]
        · let V : (a₀ ⟶ a₀) ⥤ (a₀.obj ⟶ a₀.obj) := (SyllepticCentre.IsCompatible a₀ a₀).ι
          have : V.Additive := ⟨rfl⟩
          refine (V.map_sum _ _).trans ?_
          change ∑ j, (i.inv ≫ b.π j ≫ (q' j).hom) ≫ (q' j).inv ≫ b.ι j ≫ i.hom = 𝟙 _
          calc _ = i.inv ≫ (∑ j, b.π j ≫ b.ι j) ≫ i.hom := by
                simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
                  Iso.hom_inv_id_assoc]
            _ = _ := by rw [IsBilimit.total hb]; simp }
  have hL (a : SyllepticCentre Br) :
      ∃ A : GradedTwoVect k PUnit.{1}, Nonempty (Legs (fun _ => a₀) A a) := by
    refine exists_legs hX (hS _ _) (hS _ _)
      (fun w => (hasAdjoints_syllepticCentre w (hF.hasAdjoints _)).1) fun e he ⟨r⟩ => ?_
    let V : (a ⟶ a) ⥤ (a.obj ⟶ a.obj) := (SyllepticCentre.IsCompatible a a).ι
    obtain ⟨w, hw, hwe⟩ := h2 a e.obj (fun h => he ((IsZero.iff_id_eq_zero _).2
      (ObjectProperty.hom_ext _ ((IsZero.iff_id_eq_zero _).1 h)))) ⟨r.map V⟩
    exact ⟨⟨w, hw⟩, fun h => hwe ((IsZero.iff_id_eq_zero _).2
      (congrArg (fun η => η.hom) ((IsZero.iff_id_eq_zero _).1 h)))⟩
  have hn (n : ℕ) : ∃ a : SyllepticCentre Br, Module.finrank k (𝟙 a ⟶ 𝟙 a) = n := by
    obtain ⟨a, ha⟩ := h3 n
    let e : (𝟙 a ⟶ 𝟙 a) ≃ₗ[k] (𝟙 a.obj ⟶ 𝟙 a.obj) :=
      { toFun := fun η => η.hom
        invFun := fun η => ObjectProperty.homMk η
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ⟨a, e.finrank_eq.trans ha⟩
  obtain ⟨F, hF, hF'⟩ := exists_isLinearBiequivalence_twoVect hX hL hn
  obtain ⟨I, hI, hI'⟩ := exists_inverse_twoVect hF hF'
  exact ⟨hB.isLinear, I, a₀, hI, ha₀, hI'⟩

end

end HigherFusion.CentreNondegenerate
