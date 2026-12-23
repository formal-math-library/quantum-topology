import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictDGPoints
import Canon.Lemmas.LanglandsTheory.ChartDetect.PointEqualizer
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Closed
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.ZeroValues
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.IndProjectivePoints
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Sections of prestacks classified by ind-projective functors

Let a prestack in groupoids over the points of a reduced algebra of finite type be classified on
reduced algebras by an ind-projective functor of sets.  Two elements of such a functor agree on a
closed locus, so the image of a section is a cut-out locus to which crystals supported in it
restrict faithfully; sections that differ at every rational point have disjoint images.

## Main results

* `LanglandsTheory.Hecke.exists_finset_eq_of_isIndProjective`: two elements agree where finitely
  many functions vanish;
* `LanglandsTheory.Hecke.exists_cutOut_sections`: the loci of finitely many sections.
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry SSet DerivedGeometry InfinityCat
  LanglandsStatement

noncomputable section

namespace LanglandsTheory.Hecke

open DerivedGeometry.Prestack Kashiwara LanglandsSpectral

variable {k : Type u} [Field k] {R : CommAlgCat.{u} k}
  {F : CommAlgCat.{u} k ⥤ Type (u + 1)}
  {p : F ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj
    ((algSpec (CommRingCat.of k)).obj (op R)) ⋙ uliftFunctor.{u + 1}}

/-- **Two elements of an ind-projective functor agree on a closed subscheme**: over a Noetherian
algebra they agree after exactly the changes of algebra that kill finitely many functions. -/
theorem exists_finset_eq_of_isIndProjective
    (hp : IsIndProjectiveOnAlgebras.{u, u + 1} (k := CommRingCat.of k) (F := F) p)
    (B : CommAlgCat.{u} k) [IsNoetherianRing B] (b b' : F.obj B) :
    ∃ t : Finset B, ∀ (A : CommAlgCat.{u} k) (g : B ⟶ A),
      F.map g b = F.map g b' ↔ ∀ x ∈ t, g.hom x = 0 := by
  obtain ⟨J, _, _, Z, ι, hι, hproj⟩ := hp
  obtain ⟨j₁, z₁, rfl⟩ := hι.exists_preimage B b
  obtain ⟨j₂, z₂, rfl⟩ := hι.exists_preimage B b'
  let l := IsFiltered.max j₁ j₂
  obtain ⟨q, hq, -⟩ := hproj l
  have : IsProper q.left := LanglandsSpectral.isProper_of_isProjectiveOver hq
  have : IsSeparated (Z.obj l).hom := by
    have h : IsSeparated (q.left ≫ ((algSpec (CommRingCat.of k)).obj (op R)).hom) := inferInstance
    rwa [Over.w q] at h
  let y₁ : testScheme B ⟶ Z.obj l := z₁.down ≫ Z.map (IsFiltered.leftToMax j₁ j₂)
  let y₂ : testScheme B ⟶ Z.obj l := z₂.down ≫ Z.map (IsFiltered.rightToMax j₁ j₂)
  have h₁ : (ι l).app B ⟨y₁⟩ = (ι j₁).app B z₁ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (hι.naturality _) B) z₁
  have h₂ : (ι l).app B ⟨y₂⟩ = (ι j₂).app B z₂ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (hι.naturality _) B) z₂
  rw [← h₁, ← h₂]
  obtain ⟨I, hI⟩ := exists_ideal_testHom_comp_eq_iff y₁ y₂
  obtain ⟨t, ht⟩ := (isNoetherianRing_iff_ideal_fg B).1 ‹_› I
  refine ⟨t, fun A g => ?_⟩
  have hnat : ∀ y : testScheme B ⟶ Z.obj l,
      F.map g ((ι l).app B ⟨y⟩) = (ι l).app A ⟨testHom g ≫ y⟩ := fun y =>
    (NatTrans.naturality_apply (ι l) g (⟨y⟩ : ((Scheme.schemePoints (CommRingCat.of k)).obj
      (Z.obj l) ⋙ uliftFunctor.{u + 1}).obj B)).symm
  refine (Eq.congr (hnat y₁) (hnat y₂)).trans ?_
  refine (hι.injective l A).eq_iff.trans ?_
  refine (Iff.trans ⟨fun h => congrArg ULift.down h, fun h => congrArg ULift.up h⟩
    (hI A g)).trans ?_
  rw [← ht]
  exact Ideal.span_le.trans ⟨fun h x hx => h hx, fun h x hx => h x hx⟩

variable [CharZero k] {W : ClassicalPrestack k} {c : ∀ w : W.obj, F.obj (W.p.obj w)}

/-- **Finitely many sections of a classified prestack have cut-out images.**  Let `W` be classified
on reduced algebras over the points of `R` by a functor ind-projective over it and let sections of
`W` differ at every rational point.  Their images are disjoint cut-out loci, the dg points of the
sections lie in them and crystals supported in one restrict faithfully to its section. -/
theorem exists_cutOut_sections [IsAlgClosed k]
    (P : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory)
    (hR : Algebra.FiniteType k R) (hR' : IsReduced R)
    (hp : IsIndProjectiveOnAlgebras.{u, u + 1} (k := CommRingCat.of k) (F := F) p)
    (hc : ∀ {w w' : W.obj} (φ : w ⟶ w'), F.map (W.p.map φ) (c w) = c w')
    (hP : ∀ w : W.obj,
      (coyonedaIsoSchemePoints R).inv.app _ (p.app _ (c w)).down = ClassicalPrestack.valueAt P w)
    (hiso : ∀ {w w' : W.obj} (e : W.p.obj w = W.p.obj w'), IsReduced (W.p.obj w) →
      F.map (eqToHom e) (c w) = c w' → ∃! φ : w ⟶ w', W.p.map φ = eqToHom e)
    {ι : Type} (G : ι → ((ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory ⥤ᵇ
      W.toBasedCategory))
    (hG : ∀ i, (G i).comp P = BasedFunctor.id _)
    (hne : ∀ i j, i ≠ j → ∀ r : R ⟶ CommAlgCat.of k k,
      IsEmpty ((G i).obj ((coyoneda.obj (op R)).elementsMk _ r) ⟶
        (G j).obj ((coyoneda.obj (op R)).elementsMk _ r))) :
    ∃ S O : ι → Set W.obj, (∀ i, CutOut W (S i) (O i)) ∧ (∀ i j, i ≠ j → S i ⊆ O j) ∧
      (∀ i (q : (dgPoints (ClassicalPrestack.deRham
          (ClassicalPrestack.ofFunctor (coyoneda.obj (op R)))) : SSet.{u + 1}) _⦋0⦌),
        (dgPointsMap (ClassicalPrestack.deRhamMap (G i))).app _ q ∈ dgPointsIn
          ((Hom.points (𝟙 (ClassicalPrestack.deRham W))).app _ ⁻¹' deRhamSet W (S i))) ∧
      ∀ i, ∀ M : qcohHo.obj (op (ClassicalPrestack.deRham W)),
        (∀ y ∈ dgPointsIn ((Hom.points (𝟙 (ClassicalPrestack.deRham W))).app _ ⁻¹'
            deRhamSet W (O i)), ∀ (d : ℤ) a,
          ((valueTuple (ClassicalPrestack.deRham W) M.as.as y).obj
            a).toDGModule.HomologyVanishes d) →
        ∀ X, Function.Bijective fun f : M ⟶ X =>
          (sheafPullback (ClassicalPrestack.deRhamMap (G i))).map f := by
  have := quasicategory_dgAlgebra k
  have := fun T : Prestack k => (isStableCategory_qcoh T).quasicategory
  let E := ClassicalPrestack.ofFunctor (coyoneda.obj (op R))
  let z₀ : E.obj := (coyoneda.obj (op R)).elementsMk R (𝟙 R)
  let x : ι → F.obj R := fun i => F.map (eqToHom ((G i).w_obj z₀)) (c ((G i).obj z₀))
  let v : ∀ w : W.obj, R ⟶ W.p.obj w := fun w => ClassicalPrestack.valueAt P w
  have hv : ∀ {w w' : W.obj} (φ : w ⟶ w'), v w ≫ W.p.map φ = v w' := fun φ =>
    ClassicalPrestack.valueAt_naturality P φ
  -- the invariant and the base of a point of a section
  have hGc : ∀ i (z : E.obj),
      F.map (eqToHom ((G i).w_obj z)) (c ((G i).obj z)) = F.map z.2 (x i) := fun i z => by
    let χ : z₀ ⟶ z := CategoryOfElements.homMk z₀ z z.2 (by
      show 𝟙 R ≫ z.2 = z.2
      exact Category.id_comp _)
    have aux : ∀ {A A' B B' : CommAlgCat.{u} k} (m : A' ⟶ B') (f : A ⟶ B) (e : A' = A)
        (e' : B' = B), m = eqToHom e ≫ f ≫ eqToHom e'.symm → ∀ a : F.obj A',
          F.map (eqToHom e') (F.map m a) = F.map f (F.map (eqToHom e) a) := by
      rintro A A' B B' m f rfl rfl rfl a
      simp
    exact (congrArg (F.map (eqToHom ((G i).w_obj z))) (hc ((G i).map χ)).symm).trans
      (aux (W.p.map ((G i).map χ)) z.2 ((G i).w_obj z₀) ((G i).w_obj z)
        (Functor.congr_hom (G i).w χ) (c ((G i).obj z₀)))
  have hGv : ∀ i (z : E.obj), v ((G i).obj z) = z.2 ≫ eqToHom ((G i).w_obj z).symm := fun i z => by
    have h := ClassicalPrestack.valueAt_comp (G i) P z
    rw [hG i] at h
    have h' : z.2 = v ((G i).obj z) ≫ eqToHom ((G i).w_obj z) := by
      refine Eq.trans ?_ h
      exact (Category.comp_id _).symm
    have aux : ∀ {A B : CommAlgCat.{u} k} (f : R ⟶ A) (g : R ⟶ B) (e : B = A),
        f = g ≫ eqToHom e → g = f ≫ eqToHom e.symm := by
      rintro A B f g rfl rfl
      simp
    exact aux _ _ _ h'
  let S : ι → Set W.obj := fun i => {b | F.map (v b) (x i) = c b}
  have hS : ∀ i {b b' : W.obj}, (b ⟶ b') → b ∈ S i → b' ∈ S i := fun i {b b'} φ hb =>
    show F.map (v b') (x i) = c b' by rw [← hv φ, Functor.map_comp_apply, hb, hc φ]
  have hmemS : ∀ i (z : E.obj), (G i).obj z ∈ S i := fun i z => by
    have aux : ∀ {A B : CommAlgCat.{u} k} (e : B = A) (a : F.obj B),
        F.map (eqToHom e.symm) (F.map (eqToHom e) a) = a := by
      rintro A B rfl a
      simp
    exact (congrArg (fun f => F.map f (x i)) (hGv i z)).trans
      ((F.map_comp_apply _ _ _).trans ((congrArg _ (hGc i z).symm).trans (aux _ _)))
  -- equations at every point over a reduced algebra
  have hcut : ∀ i, ∀ a : W.obj, IsReduced (W.p.obj a) → ∃ t : Finset (W.p.obj a),
      ∀ (b : W.obj) (φ : a ⟶ b), b ∈ S i ↔ ∀ y ∈ t, (W.p.map φ).hom y = 0 := fun i a ha => by
    classical
    obtain ⟨-, -, -, -, -, -, hdesc⟩ :=
      LanglandsSpectral.exists_points_of_isIndProjectiveOnAlgebras hR hR' p hp
    obtain ⟨B, g, b₀, hB, -, hb₀⟩ := hdesc _ ha (c a)
    have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
    let v₀ : R ⟶ B := (coyonedaIsoSchemePoints R).inv.app B (p.app B b₀).down
    have hnat : ∀ (H : CommAlgCat.{u} k ⥤ Type u) (α : H ⟶ coyoneda.obj (op R))
        (q : F ⟶ H ⋙ uliftFunctor.{u + 1}) (A : CommAlgCat.{u} k) (g : B ⟶ A) (b : F.obj B),
        (α.app B (q.app B b).down : R ⟶ B) ≫ g = α.app A (q.app A (F.map g b)).down := by
      intro H α q A g b
      rw [NatTrans.naturality_apply q g b]
      exact (NatTrans.naturality_apply α g (q.app B b).down).symm
    have hva : v₀ ≫ g = v a :=
      (hnat _ (coyonedaIsoSchemePoints R).inv p _ g b₀).trans
        ((congrArg (fun b => (coyonedaIsoSchemePoints R).inv.app _ (p.app _ b).down) hb₀).trans
          (hP a))
    obtain ⟨t₀, ht₀⟩ := exists_finset_eq_of_isIndProjective hp B (F.map v₀ (x i)) b₀
    refine ⟨t₀.image g.hom, fun b φ => ?_⟩
    rw [Finset.forall_mem_image]
    refine Iff.trans ?_ (ht₀ _ (g ≫ W.p.map φ))
    rw [← Functor.map_comp_apply, ← Category.assoc, hva, hv φ, Functor.map_comp_apply F g, hb₀,
      hc φ]
    rfl
  have h := fun i => cutOut_avoiding_of_isReduced (hS i) fun a ha =>
    (hcut i a ha).imp fun t ht b φ _ => ht b φ
  refine ⟨S, fun i => avoiding W (S i), h, fun i j hij b hb b' φ hb' hbj => ?_, fun i q => ?_,
    fun i M hM X => ?_⟩
  · -- the algebra where two sections agree has a rational point
    have hbi : F.map (v b') (x i) = c b' := hS i φ hb
    have := Algebra.FiniteType.isNoetherianRing k R
    obtain ⟨t, ht⟩ := exists_finset_eq_of_isIndProjective hp R (x i) (x j)
    have hzero := (ht _ (v b')).1 (hbi.trans (Eq.symm hbj))
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (RingHom.ker (v b').hom) (RingHom.ker_ne_top _)
    have : Algebra.IsAlgebraic k (R ⧸ m) :=
      have : Algebra.FiniteType k (R ⧸ m) := inferInstance
      have : Module.Finite k (R ⧸ m) :=
        letI := Ideal.Quotient.field m
        finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
      inferInstance
    have hk : Function.Bijective (algebraMap k (R ⧸ m)) :=
      letI := Ideal.Quotient.field m
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let r : R ⟶ CommAlgCat.of k k := CommAlgCat.ofHom
      ((AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ m)) hk).symm.toAlgHom.comp
        (Ideal.Quotient.mkₐ k m))
    have hr : F.map r (x i) = F.map r (x j) := (ht _ r).2 fun y hy => by
      show (AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ m)) hk).symm (Ideal.Quotient.mk m y) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (hle (hzero y hy)), map_zero]
    let z : E.obj := (coyoneda.obj (op R)).elementsMk _ r
    have hzi := hGc i z
    have hzj := hGc j z
    have hred : IsReduced (W.p.obj ((G i).obj z)) := by
      rw [(G i).w_obj z]
      exact (inferInstance : IsReduced k)
    have aux : ∀ {A B C : CommAlgCat.{u} k} (e : A = C) (e' : B = C) (a : F.obj A) (b : F.obj B),
        F.map (eqToHom e) a = F.map (eqToHom e') b → F.map (eqToHom (e.trans e'.symm)) a = b := by
      rintro A B C rfl rfl a b h
      simpa using h
    obtain ⟨θ, -, -⟩ := hiso (((G i).w_obj z).trans ((G j).w_obj z).symm) hred
      (aux _ _ _ _ (hzi.trans (hr.trans hzj.symm)))
    exact (hne i j hij r).false θ
  · let z := ClassicalPrestack.classicalPointAt q
    show ClassicalPrestack.classicalPointAt
      ((dgPointsMap (ClassicalPrestack.deRhamMap (G i))).app _ q) ∈ S i
    have hq : ClassicalPrestack.classicalPointAt
        ((dgPointsMap (ClassicalPrestack.deRhamMap (G i))).app _ q) = (G i).obj z :=
      congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app
        (ClassicalPrestack.dgPointsMap_classicalPoints (G i)) (op ⦋0⦌)) q)
    rw [hq]
    exact hmemS i z
  · have hSG : ∀ z, IsReduced (E.p.obj z) → (G i).obj z ∈ S i := fun z _ => hmemS i z
    refine Exists.elim ((h i).exists_isLeftAdjoint_dmodPullback (G i) hSG
      (fun z z' hz' => ⟨fun χ χ' e => CategoryOfElements.ext _ _ _ ?_, fun μ => ?_⟩)
      (fun b hb hred => ?_)) fun L hL => ?_
    · -- a morphism is known from its algebra map
      have e' := congrArg W.p.map e
      have hχ := Functor.congr_hom (G i).w χ
      have hχ' := Functor.congr_hom (G i).w χ'
      simp only [Functor.comp_map] at hχ hχ'
      rw [hχ, hχ', cancel_epi, cancel_mono] at e'
      exact e'
    · let f : z.1 ⟶ z'.1 :=
        eqToHom ((G i).w_obj z).symm ≫ W.p.map μ ≫ eqToHom ((G i).w_obj z')
      have aux : ∀ {A A' B B' : CommAlgCat.{u} k} (a : R ⟶ A) (a' : R ⟶ B) (m : A' ⟶ B')
          (e : A' = A) (e' : B' = B) (va : R ⟶ A') (vb : R ⟶ B'), va = a ≫ eqToHom e.symm →
          vb = a' ≫ eqToHom e'.symm → va ≫ m = vb →
          a ≫ eqToHom e.symm ≫ m ≫ eqToHom e' = a' ∧
            eqToHom e ≫ (eqToHom e.symm ≫ m ≫ eqToHom e') ≫ eqToHom e'.symm = m := by
        rintro A A' B B' a a' m rfl rfl va vb h₁ h₂ h₃
        simp_all
      obtain ⟨hf, hf'⟩ := aux z.2 z'.2 (W.p.map μ) ((G i).w_obj z) ((G i).w_obj z') _ _
        (hGv i z) (hGv i z') (hv μ)
      let χ : z ⟶ z' := CategoryOfElements.homMk z z' f hf
      have hχ : W.p.map ((G i).map χ) = W.p.map μ :=
        (Functor.congr_hom (G i).w χ).trans hf'
      obtain ⟨θ, ⟨hθ, hθ'⟩, -⟩ := W.existsUnique_factor ((G i).map χ) μ (𝟙 _) (by simp [hχ])
      have hz'' : IsReduced (W.p.obj ((G i).obj z')) := by
        rw [(G i).w_obj z']
        exact hz'
      have : θ = 𝟙 _ := (hiso rfl hz'' (by simp)).unique (by simpa using hθ) (by simp)
      exact ⟨χ, by simpa [this] using hθ'⟩
    · let z : E.obj := (coyoneda.obj (op R)).elementsMk _ (v b)
      refine ⟨z, ⟨(hiso ((G i).w_obj z) ?_ ?_).choose⟩⟩
      · rw [(G i).w_obj z]
        exact hred
      · exact (hGc i z).trans hb
    · obtain ⟨hL, hff, himg⟩ := hL
      exact hL.bijective_map_of_mem_essentialImage hff
        ((himg M.as.as).2 (mem_zeroCrystals_of_forall_homologyVanishes _ hM)) X

end LanglandsTheory.Hecke

end
