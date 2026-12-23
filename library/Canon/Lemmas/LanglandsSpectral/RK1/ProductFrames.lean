import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.Frames
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Frames of the atlas `S ⟶ S × X` of a pointed prestack

Let `G₀` be a point of a prestack in groupoids `X`.  The points of `S × X` with a frame of the
second component at `G₀` form the bundle over which the atlas `S ⟶ S × X` is a section, and over
each algebra this bundle is equivalent to `S`.

## Main definitions and results

* `LanglandsSpectral.RK1.prodAtlas S G₀`;
* `LanglandsSpectral.RK1.prodFrameBundle S G₀`, with `prodFrameSection` and
  `prodFrameBase`;
* `LanglandsSpectral.RK1.isEquivalence_inducedFunctor_prodFrameSection`;
* `LanglandsSpectral.RK1.exists_smooth_reach_prodAtlas`.
-/

universe u

open CategoryTheory Opposite Limits

noncomputable section

namespace LanglandsSpectral.RK1

open DerivedGeometry DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k]

/-- The comparison of the two algebras of a point of a product is the equality. -/
theorem prod_iso_hom {X Y : ClassicalPrestack k} (P : FiberProductPoint X.toFinal Y.toFinal) :
    P.iso.hom = eqToHom P.base_eq.symm := by
  have := P.isHomLift
  have h := IsHomLift.fac' (ClassicalPrestack.base k).p (𝟙 (X.p.obj P.fst)) P.iso.hom
  simp at h
  exact h

/-- The algebra map of the second component of a morphism of a product is that of the first. -/
theorem prod_map_snd {X Y : ClassicalPrestack k} {P Q : FiberProductPoint X.toFinal Y.toFinal}
    (m : P ⟶ Q) :
    Y.p.map m.snd = eqToHom P.base_eq ≫ X.p.map m.fst ≫ eqToHom Q.base_eq.symm := by
  have h : X.p.map m.fst ≫ Q.iso.hom = P.iso.hom ≫ Y.p.map m.snd := m.w
  rw [prod_iso_hom, prod_iso_hom] at h
  change X.p.map m.fst ≫ eqToHom Q.base_eq.symm = eqToHom P.base_eq.symm ≫ Y.p.map m.snd at h
  simp [h]

variable (S : ClassicalPrestack k) {X : ClassicalPrestack k}
  (G₀ : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory)

/-- The algebra map of a frame moved along a map of algebras. -/
theorem map_point_comp_frame {R : CommAlgCat.{u} k} {x : X.obj} (β : R ⟶ X.p.obj x)
    (ψ : Frame G₀ X.toFinal x) :
    X.p.map (G₀.map β ≫ ψ.1) = eqToHom (G₀.w_obj R) ≫ β := by
  have key : ∀ {A B B' : CommAlgCat.{u} k} (h₁ : A = R) (h₂ : X.p.obj x = B) (h₃ : B = B')
      (h₄ : X.p.obj x = B'),
      (eqToHom h₁ ≫ β ≫ eqToHom h₂) ≫ eqToHom h₃ = eqToHom h₁ ≫ β ≫ eqToHom h₄ := by
    rintro A B B' rfl rfl rfl -
    simp
  refine (X.p.map_comp _ _).trans
    ((congrArg₂ (· ≫ ·) (Functor.congr_hom G₀.w β) ψ.2).trans ?_)
  exact (key _ _ _ rfl).trans (congrArg (eqToHom _ ≫ ·) (Category.comp_id β))

/-- The atlas `S ⟶ S × X` given by a point of `X`. -/
def prodAtlas : S.toBasedCategory ⥤ᵇ (S.prod X).toBasedCategory :=
  prodLift (BasedFunctor.id _) (S.toFinal.comp G₀)

/-- The projection to `S` undoes the atlas. -/
theorem prodAtlas_comp_fst :
    (prodAtlas S G₀).toFunctor ⋙ (fiberProductFst S.toFinal X.toFinal).toFunctor =
      CategoryTheory.Functor.id S.obj :=
  rfl

/-- The second component of a point that the atlas reaches has a frame. -/
theorem framedProperty_snd {x : (S.prod X).obj}
    (h : framedProperty (prodAtlas S G₀) (fiberProductFst S.toFinal X.toFinal) x) :
    framedProperty G₀ X.toFinal ((fiberProductSnd S.toFinal X.toFinal).obj x) := by
  obtain ⟨φ⟩ := h
  exact ⟨(frames G₀ X.toFinal).map φ.1.snd (framedProperty_obj (V := X.toFinal) G₀.w _).some⟩

/-- The points of the product that the atlas reaches, to those of `X` with a frame. -/
def prodFramedSnd :
    (framedProperty (prodAtlas S G₀) (fiberProductFst S.toFinal X.toFinal)).FullSubcategory ⥤
      (framedProperty G₀ X.toFinal).FullSubcategory :=
  (framedProperty G₀ X.toFinal).lift (ObjectProperty.ι _ ⋙ (fiberProductSnd _ _).toFunctor)
    fun x => framedProperty_snd S G₀ x.property

/-- The bundle of frames of the second component over the reached points. -/
abbrev prodFrameBundle : ClassicalPrestack k :=
  elementsPrestack (framed (prodAtlas S G₀) (fiberProductFst S.toFinal X.toFinal))
    (prodFramedSnd S G₀ ⋙ (framedProperty G₀ X.toFinal).ι ⋙ frames G₀ X.toFinal)

/-- Forgetting the frame. -/
abbrev prodFrameProj : (prodFrameBundle S G₀).toBasedCategory ⥤ᵇ
    (framed (prodAtlas S G₀) (fiberProductFst S.toFinal X.toFinal)).toBasedCategory :=
  elementsProj _ _

/-- The component in `S` of a point with a frame. -/
def prodFrameBase : (prodFrameBundle S G₀).toBasedCategory ⥤ᵇ S.toBasedCategory :=
  (prodFrameProj S G₀).comp (framedBase (prodAtlas S G₀) (fiberProductFst S.toFinal X.toFinal))

/-- The points of the atlas with the frame of identities. -/
def prodFrameSection : S.toBasedCategory ⥤ᵇ (prodFrameBundle S G₀).toBasedCategory where
  toFunctor :=
    { obj s := ⟨⟨(prodAtlas S G₀).obj s, framedProperty_obj (prodAtlas_comp_fst S G₀) s⟩,
        (autFramesEquiv (V := X.toFinal) G₀.w (S.p.obj s)).symm ⟨𝟙 _, X.p.map_id _⟩⟩
      map m := CategoryOfElements.homMk _ _ (ObjectProperty.homMk ((prodAtlas S G₀).map m))
        ((frameSection (V := X.toFinal) G₀.w).map (S.p.map m)).2
      map_id s := CategoryOfElements.ext _ _ _
        (ObjectProperty.hom_ext _ ((prodAtlas S G₀).map_id s))
      map_comp m n := CategoryOfElements.ext _ _ _
        (ObjectProperty.hom_ext _ ((prodAtlas S G₀).map_comp m n)) }
  w := (prodAtlas S G₀).w

/-- The component of the frame of identities is the point. -/
theorem prodFrameSection_comp_prodFrameBase :
    (prodFrameSection S G₀).toFunctor ⋙ (prodFrameBase S G₀).toFunctor =
      CategoryTheory.Functor.id S.obj :=
  rfl

/-- Over one algebra the points with a frame of the second component are the points of `S`. -/
theorem isEquivalence_inducedFunctor_prodFrameBase (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (prodFrameBase S G₀) R)).IsEquivalence
        where
  faithful := ⟨fun {a b} f g h => by
    refine Functor.Fiber.hom_ext (CategoryOfElements.ext _ _ _ (ObjectProperty.hom_ext _
      (FiberProductPoint.Hom.ext (congrArg (fun t => t.1) h) ?_)))
    have hX : X.p.map f.1.1.hom.snd = X.p.map g.1.1.hom.snd :=
      (prod_map_snd f.1.1.hom).trans (Eq.trans
        (congrArg (fun t => eqToHom _ ≫ S.p.map t ≫ eqToHom _) (congrArg (fun t => t.1) h))
        (prod_map_snd g.1.1.hom).symm)
    let φ : Frame G₀ X.toFinal a.1.1.obj.snd := a.1.2
    let ψ : Frame G₀ X.toFinal b.1.1.obj.snd := b.1.2
    have := isIso_frame G₀ X.toFinal φ
    have e₁ := frames_fac G₀ X.toFinal f.1.1.hom.snd φ
    have e₂ := frames_fac G₀ X.toFinal g.1.1.hom.snd φ
    rw [show (frames G₀ X.toFinal).map f.1.1.hom.snd φ = ψ from f.1.2] at e₁
    rw [show (frames G₀ X.toFinal).map g.1.1.hom.snd φ = ψ from g.1.2] at e₂
    refine (cancel_epi φ.1).1 (e₁.symm.trans (Eq.trans ?_ e₂))
    exact congrArg (fun t => G₀.map t ≫ ψ.1) hX⟩
  full := ⟨fun {a b} m => by
    let x : FiberProductPoint S.toFinal X.toFinal := a.1.1.obj
    let y : FiberProductPoint S.toFinal X.toFinal := b.1.1.obj
    let φ : Frame G₀ X.toFinal x.snd := a.1.2
    let ψ : Frame G₀ X.toFinal y.snd := b.1.2
    have := isIso_frame G₀ X.toFinal φ
    let l : x.fst ⟶ y.fst := m.1
    let β : X.p.obj x.snd ⟶ X.p.obj y.snd :=
      eqToHom x.base_eq ≫ S.p.map l ≫ eqToHom y.base_eq.symm
    let n : x.snd ⟶ y.snd := inv φ.1 ≫ G₀.map β ≫ ψ.1
    have hn : X.p.map n = β := by
      have hφ : X.p.map (inv φ.1) = eqToHom (frames_base_eq G₀ X.toFinal x.snd).symm := by
        rw [Functor.map_inv, IsIso.inv_eq_of_hom_inv_id]
        rw [φ.2, eqToHom_trans, eqToHom_refl]
      exact ((X.p.map_comp _ _).trans (congrArg₂ (· ≫ ·) hφ (map_point_comp_frame G₀ β ψ))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ β) (eqToHom_trans _ _)).trans
          (Category.id_comp β)))
    let μ : x ⟶ y :=
      { fst := l
        snd := n
        w := by
          change S.p.map l ≫ y.iso.hom = x.iso.hom ≫ X.p.map n
          rw [hn, prod_iso_hom, prod_iso_hom]
          change S.p.map l ≫ eqToHom y.base_eq.symm =
            eqToHom x.base_eq.symm ≫ eqToHom x.base_eq ≫ S.p.map l ≫ eqToHom y.base_eq.symm
          simp }
    let χ : a.1 ⟶ b.1 := CategoryOfElements.homMk _ _ (ObjectProperty.homMk μ)
      (frames_map_eq G₀ X.toFinal n φ ψ (by
        change G₀.map (X.p.map n) ≫ ψ.1 = φ.1 ≫ n
        rw [hn]
        exact (IsIso.hom_inv_id_assoc φ.1 _).symm))
    have : (prodFrameBundle S G₀).p.IsHomLift (𝟙 R) χ := by
      rw [← (prodFrameBase S G₀).isHomLift_iff]
      exact m.2
    exact ⟨⟨χ, this⟩, Functor.Fiber.hom_ext rfl⟩⟩
  essSurj := ⟨fun z => ⟨⟨(prodFrameSection S G₀).obj z.1,
    ((prodFrameSection S G₀).w_obj z.1).trans z.2⟩, ⟨eqToIso (Subtype.ext rfl)⟩⟩⟩

/-- Over one algebra the frames of identities are all the points with a frame of the second
component, up to isomorphism. -/
theorem isEquivalence_inducedFunctor_prodFrameSection (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (prodFrameSection S G₀) R)).IsEquivalence := by
  let I := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (prodFrameSection S G₀) R)
  let J := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (prodFrameBase S G₀) R)
  have : J.IsEquivalence := isEquivalence_inducedFunctor_prodFrameBase S G₀ R
  let e : I ⋙ J ≅ 𝟭 _ := NatIso.ofComponents (fun _ => Iso.refl _) fun m =>
    Functor.Fiber.hom_ext (by
      change Functor.Fiber.fiberInclusion.map ((I ⋙ J).map m ≫ 𝟙 _) =
        Functor.Fiber.fiberInclusion.map (𝟙 _ ≫ m)
      rw [Category.comp_id, Category.id_comp]
      rfl)
  have : (I ⋙ J).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_right I J

/-- A map of algebras conjugated by equalities keeps smoothness and the primes it reaches. -/
theorem smooth_eqToHom_comp {A A' B B' : CommAlgCat.{u} k} (hA : A = A') (hB : B = B') (f : A ⟶ B)
    {p : PrimeSpectrum A'} (hsm : f.hom.toRingHom.Smooth)
    (hp : PrimeSpectrum.comap (eqToHom hA).hom.toRingHom p ∈
      Set.range (PrimeSpectrum.comap f.hom.toRingHom)) :
    (eqToHom hA.symm ≫ f ≫ eqToHom hB).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (eqToHom hA.symm ≫ f ≫ eqToHom hB).hom.toRingHom) := by
  subst hA hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ⟨hsm, hp⟩

/-- If the point reaches `X` smooth locally, the atlas reaches `S × X` smooth locally. -/
theorem exists_smooth_reach_prodAtlas
    (hG₀ : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)),
      ∃ (z : (ClassicalPrestack.base k).obj) (b : X.obj) (m : x ⟶ b), Nonempty (G₀.obj z ⟶ b) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    (x : (S.prod X).obj) (p : PrimeSpectrum ((S.prod X).p.obj x)) :
    ∃ (z : S.obj) (b : (S.prod X).obj) (m : x ⟶ b), Nonempty ((prodAtlas S G₀).obj z ⟶ b) ∧
      ((S.prod X).p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((S.prod X).p.map m).hom.toRingHom) := by
  obtain ⟨x₁, x₂, i, hi⟩ := x
  let x : FiberProductPoint S.toFinal X.toFinal := ⟨x₁, x₂, i, hi⟩
  have hb : X.p.obj x₂ = S.p.obj x₁ := x.base_eq
  change PrimeSpectrum (S.p.obj x₁) at p
  obtain ⟨R, b₂, n, ⟨g⟩, hsm, hp⟩ :=
    hG₀ x₂ (PrimeSpectrum.comap (eqToHom hb : X.p.obj x₂ ⟶ S.p.obj x₁).hom.toRingHom p)
  obtain ⟨y₁, l, hl⟩ := S.exists_lift x₁ (eqToHom hb.symm ≫ X.p.map n)
  have hy : S.p.obj y₁ = X.p.obj b₂ := IsHomLift.codomain_eq S.p (eqToHom hb.symm ≫ X.p.map n) l
  have hlmap : S.p.map l = eqToHom hb.symm ≫ X.p.map n ≫ eqToHom hy.symm := by
    simpa using IsHomLift.fac' S.p (eqToHom hb.symm ≫ X.p.map n) l
  obtain ⟨hsm', hp'⟩ := smooth_eqToHom_comp hb hy.symm (X.p.map n) hsm hp
  rw [← hlmap] at hsm' hp'
  let y : FiberProductPoint S.toFinal X.toFinal :=
    ⟨y₁, b₂, eqToIso hy, IsHomLift.of_fac' (ClassicalPrestack.base k).p (𝟙 _) _ rfl hy.symm
      (by exact ((Category.id_comp _).trans (Category.id_comp _)).symm)⟩
  let μ : x ⟶ y :=
    { fst := l
      snd := n
      w := by
        change S.p.map l ≫ eqToHom hy = i.hom ≫ X.p.map n
        rw [show i.hom = eqToHom hb.symm from prod_iso_hom x, hlmap]
        change (eqToHom hb.symm ≫ X.p.map n ≫ eqToHom hy.symm) ≫ eqToHom hy =
          eqToHom hb.symm ≫ X.p.map n
        simp }
  let ν : (prodAtlas S G₀).obj y₁ ⟶ y :=
    { fst := 𝟙 _
      snd := (frames G₀ X.toFinal).map g (framedProperty_obj (V := X.toFinal) G₀.w R).some |>.1
        |> (G₀.map (eqToHom hy) ≫ ·)
      w := by
        change S.p.map (𝟙 y₁) ≫ eqToHom hy = eqToHom (G₀.w_obj _).symm ≫ X.p.map (_ ≫ _)
        refine ((congrArg (· ≫ eqToHom hy) (S.p.map_id y₁)).trans (Category.id_comp _)).trans
          (Eq.trans ?_ (congrArg (eqToHom _ ≫ ·)
            (map_point_comp_frame G₀ (eqToHom hy) ((frames G₀ X.toFinal).map g _))).symm)
        exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eqToHom hy)
          (eqToHom_trans _ _)).trans (Category.id_comp _))).symm }
  exact ⟨y₁, y, μ, ⟨ν⟩, hsm', hp'⟩

end LanglandsSpectral.RK1

end
