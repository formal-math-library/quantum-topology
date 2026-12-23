import Canon.Lemmas.HigherCat.BoundaryFillingInvariance
import Canon.Lemmas.InfinityCat.ComponentsProduct
import Canon.Lemmas.FurtherProofs.WittPowers.Basic
import Canon.Lemmas.FurtherProofs.WittPowers.Family
import Canon.Lemmas.SSet.KanHomotopy

/-!
# The components of a `Γ`-space named by tuples of integers look alike

Let `Y` be a special `Γ`-space with Kan values. The homotopy classes of maps from a simplicial set
into `Y⟨1⟩` form a commutative monoid, and a map of `Γ`-sets from the tuples of integers to the
components of `Y` gives invertible classes of constant maps. Adding such a class moves the
boundaries in one named component to boundaries in another, so all the named components of `Y⟨1⟩`
have fillers in the same dimensions. The Segal maps carry this to the components of `Y⟨m⟩`.

## Main definitions

* `FurtherProofs.WittPowers.classes S Y`: the `Γ`-set of homotopy classes of maps from `S` to the
  values of `Y`.
* `FurtherProofs.WittPowers.constClasses S θ`: the classes of constant maps to the components
  named by `θ`.

## Main results

* `FurtherProofs.WittPowers.fills_powersFamily`: if the component named by `0` in `Y⟨1⟩` has
  fillers in dimension `n`, then so has every component named by a tuple.

See more: G. Segal, Categories and cohomology theories.
-/

open CategoryTheory HigherCat CobordismGeneral Simplicial Opposite Limits CartesianMonoidalCategory

noncomputable section

namespace FurtherProofs.WittPowers

/-! ### Maps to Kan complexes -/

/-- A power of a Kan complex is a Kan complex. -/
theorem kanComplex_power (K : SSet.{0}) [SSet.KanComplex K] (m : ℕ) :
    SSet.KanComplex (∏ᶜ fun _ : Fin m => K) := by
  refine SSet.KanComplex.iff.2 fun n i f hf => ?_
  choose τ hτ using fun j => SSet.KanComplex.hornFilling (hf.desc ≫ Pi.π (fun _ : Fin m => K) j)
  refine ⟨Pi.lift τ, fun k hk => Pi.hom_ext _ _ fun j => ?_⟩
  rw [Category.assoc, Pi.lift_π, ← SSet.horn.ι_ι i k hk, Category.assoc, ← hτ, ← Category.assoc,
    hf.ι_desc]

/-- Maps to a Kan complex with the same class are joined by one homotopy. -/
theorem nonempty_homotopy {S K : SSet.{0}} [SSet.KanComplex K] {f g : S ⟶ K}
    (h : HomotopyClass.mk f = HomotopyClass.mk g) : Nonempty (SSet.Homotopy f g) := by
  have h' := HomotopyClass.mk_eq_mk_iff.1 h
  clear h
  induction h' with
  | rel _ _ h => exact h
  | refl _ => exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
  | symm _ _ _ ih => exact SSet.KanHomotopy.homotopy_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact SSet.KanHomotopy.homotopy_trans ih₁ ih₂

/-- An edge is a homotopy between the constant maps at its ends. -/
def constHomotopy (S : SSet.{0}) {K : SSet.{0}} {y y' : K _⦋0⦌} (e : K.Edge y y') :
    SSet.Homotopy (SSet.const y : S ⟶ K) (SSet.const y') where
  h := snd _ _ ≫ SSet.yonedaEquiv.symm e.edge
  h₀ := by
    have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by ext i; fin_cases i; rfl
    refine (SSet.ι₀_snd_assoc S _).trans ((SSet.const_comp _ _).trans (congrArg SSet.const ?_))
    exact (congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => K.map g.op e.edge) h).trans e.src_eq
  h₁ := by
    have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by ext i; fin_cases i; rfl
    refine (SSet.ι₁_snd_assoc S _).trans ((SSet.const_comp _ _).trans (congrArg SSet.const ?_))
    exact (congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => K.map g.op e.edge) h).trans e.tgt_eq
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- The class of the constant maps to a component. -/
def constClass (S : SSet.{0}) {K : SSet.{0}} : SSet.π₀ K → HomotopyClass S K :=
  SSet.π₀.lift (fun y => HomotopyClass.mk (SSet.const y)) fun _ _ e =>
    HomotopyClass.mk_eq_of_homotopy (constHomotopy S e)

/-- The class of the maps from a point to a component determines the component. -/
theorem constClass_injective {K : SSet.{0}} [SSet.KanComplex K] {p q : SSet.π₀ K}
    (h : constClass Δ[0] p = constClass Δ[0] q) : p = q := by
  obtain ⟨x, rfl⟩ := p.mk_surjective
  obtain ⟨y, rfl⟩ := q.mk_surjective
  simpa using InfinityCat.mapπ₀_eq_of_homotopy (nonempty_homotopy h).some
    (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0))

/-- A map lands in the component of its vertices. -/
theorem range_le_of_vertices {S K : SSet.{0}} {g : S ⟶ K} {p : SSet.π₀ K}
    (h : ∀ v, SSet.π₀.mk (g.app (op ⦋0⦌) v) = p) :
    SSet.Subcomplex.range g ≤ componentsSubcomplex K {p} := by
  rintro ⟨L⟩ _ ⟨s, rfl⟩ i
  exact (congrArg SSet.π₀.mk
    (NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ L i).op s).symm).trans (h _)

/-! ### Addition in `Γ`-sets -/

/-- Maps of special `Γ`-sets respect addition. -/
theorem app_add {A B : SegalGamma ⥤ Type}
    (hA : ∀ m, Function.Bijective (GammaSetMonoid.components A m))
    (hB : ∀ m, Function.Bijective (GammaSetMonoid.components B m)) (τ : A ⟶ B)
    (x y : A.obj (1 : ℕ)) :
    τ.app _ (GammaSetMonoid.add hA x y) = GammaSetMonoid.add hB (τ.app _ x) (τ.app _ y) := by
  refine (NatTrans.naturality_apply τ SegalGamma.fold _).trans
    ((GammaSetMonoid.map_fold hB _).trans ?_)
  have h (i : Fin 2) :
      GammaSetMonoid.components B 2 (τ.app _ (GammaSetMonoid.tuple hA ![x, y])) i =
        τ.app _ (![x, y] i) :=
    (NatTrans.naturality_apply τ (SegalGamma.segalMorphism 2 i) _).symm.trans
      (congrArg (τ.app _) (congrFun ((Equiv.ofBijective _ (hA 2)).apply_symm_apply ![x, y]) i))
  exact congrArg₂ (GammaSetMonoid.add hB) (h 0) (h 1)

/-- Maps of special `Γ`-sets respect the neutral element. -/
theorem app_zero {A B : SegalGamma ⥤ Type}
    (hA : ∀ m, Function.Bijective (GammaSetMonoid.components A m))
    (hB : ∀ m, Function.Bijective (GammaSetMonoid.components B m)) (τ : A ⟶ B) :
    τ.app _ (GammaSetMonoid.zero hA) = GammaSetMonoid.zero hB :=
  (NatTrans.naturality_apply τ SegalGamma.fromZero _).trans
    (congrArg (B.map SegalGamma.fromZero) ((hB 0).1 (funext fun i => i.elim0)))

/-- A tuple of integers is given by its entries. -/
theorem bijective_components_integerTuples (m : ℕ) :
    Function.Bijective (GammaSetMonoid.components integerTuples m) := by
  refine ⟨fun a b h => funext fun i => ?_, fun c => ⟨fun i => c i 0, funext fun i => ?_⟩⟩
  · exact congrFun (((map_segalMorphism a i).symm.trans (congrFun h i)).trans
      (map_segalMorphism b i)) 0
  · exact (map_segalMorphism _ i).trans
      (funext fun j => congrArg (c i) (Subsingleton.elim (α := Fin 1) _ _))

/-- The addition of the `Γ`-set of tuples is that of the integers. -/
theorem add_integerTuples (a b : Fin 1 → ℤ) :
    GammaSetMonoid.add bijective_components_integerTuples a b = a + b := by
  have h (i : Fin 2) : GammaSetMonoid.components integerTuples 2 ![a 0, b 0] i = ![a, b] i :=
    (map_segalMorphism _ i).trans (by
      funext j
      obtain rfl : j = 0 := Subsingleton.elim _ _
      fin_cases i <;> rfl)
  refine (congrArg₂ (GammaSetMonoid.add _) (h 0) (h 1)).symm.trans
    ((GammaSetMonoid.map_fold bijective_components_integerTuples ![a 0, b 0]).symm.trans ?_)
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  change gammaPush _ _ 0 = _
  simp [gammaPush, SegalGamma.fold, Fin.sum_univ_two]

/-- The neutral element of the `Γ`-set of tuples is zero. -/
theorem zero_integerTuples :
    GammaSetMonoid.zero bijective_components_integerTuples = (0 : Fin 1 → ℤ) := by
  funext j
  change gammaPush _ _ _ = _
  simp [gammaPush]

/-! ### Classes of maps to a `Γ`-space -/

/-- The homotopy classes of maps from `S` to the values of a `Γ`-space. -/
def classes (S : SSet.{0}) (Y : SegalGamma ⥤ SSet.{0}) : SegalGamma ⥤ Type where
  obj m := HomotopyClass S (Y.obj m)
  map f := ↾HomotopyClass.postcomp S (Y.map f)
  map_id m := by
    ext c
    obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
    exact congrArg HomotopyClass.mk (by rw [Y.map_id, Category.comp_id])
  map_comp f f' := by
    ext c
    obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
    exact congrArg HomotopyClass.mk (by rw [Y.map_comp, Category.assoc])

/-- The restriction of classes along a map of simplicial sets. -/
def restrictClasses {S S' : SSet.{0}} (φ : S ⟶ S') (Y : SegalGamma ⥤ SSet.{0}) :
    classes S' Y ⟶ classes S Y where
  app m := ↾HomotopyClass.precomp φ (Y.obj m)
  naturality m m' f := by
    ext x
    obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective x
    exact congrArg HomotopyClass.mk (Category.assoc _ _ _).symm

variable {Y : SegalGamma ⥤ SSet.{0}}

/-- The classes of the constant maps to the components named by tuples of integers. -/
def constClasses (S : SSet.{0}) (θ : integerTuples ⟶ Y ⋙ SSet.π₀Functor) :
    integerTuples ⟶ classes S Y where
  app m := ↾fun a => constClass S (θ.app m a)
  naturality m m' f := by
    ext a
    refine (congrArg (constClass S) (NatTrans.naturality_apply θ f a)).trans ?_
    change constClass S (SSet.mapπ₀ (Y.map f) (θ.app m a)) =
      HomotopyClass.postcomp S (Y.map f) (constClass S (θ.app m a))
    obtain ⟨y, hy⟩ := SSet.π₀.mk_surjective (θ.app m a)
    rw [← hy]
    exact congrArg HomotopyClass.mk (SSet.const_comp _ _).symm

/-- Classes of constant maps restrict to classes of constant maps. -/
theorem restrictClasses_constClasses {S S' : SSet.{0}} (φ : S ⟶ S')
    (θ : integerTuples ⟶ Y ⋙ SSet.π₀Functor) (b : Fin 1 → ℤ) :
    (restrictClasses φ Y).app (1 : ℕ) ((constClasses S' θ).app (1 : ℕ) b) =
      (constClasses S θ).app (1 : ℕ) b := by
  change HomotopyClass.precomp φ _ (constClass S' (θ.app (1 : ℕ) b)) =
    constClass S (θ.app (1 : ℕ) b)
  obtain ⟨y, hy⟩ := SSet.π₀.mk_surjective (θ.app (1 : ℕ) b)
  rw [← hy]
  rfl

variable (hK : ∀ m, SSet.KanComplex (Y.obj m)) (hY : ∀ m : ℕ, IsWeakEquivalence
  (Pi.lift fun β : Fin m => Y.map (SegalGamma.segalMorphism m β)))

include hK hY

/-- The classes of maps to the values of a special `Γ`-space form a special `Γ`-set. -/
theorem bijective_components_classes (S : SSet.{0}) (m : ℕ) :
    Function.Bijective (GammaSetMonoid.components (classes S Y) m) := by
  have := hK
  let σ := Pi.lift fun β : Fin m => Y.map (SegalGamma.segalMorphism m β)
  have := kanComplex_power (Y.obj (1 : ℕ)) m
  obtain ⟨r, hr, hr'⟩ := (hY m).exists_homotopyInverse
  constructor
  · intro x y hxy
    obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective x
    obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective y
    let H (i : Fin m) : SSet.Homotopy (f ≫ Y.map (SegalGamma.segalMorphism m i))
      (g ≫ Y.map (SegalGamma.segalMorphism m i)) := (nonempty_homotopy (congrFun hxy i)).some
    have e : HomotopyClass.mk (f ≫ σ) = HomotopyClass.mk (g ≫ σ) :=
      HomotopyClass.mk_eq_of_homotopy
        { h := Pi.lift fun i => (H i).h
          h₀ := Pi.hom_ext _ _ fun i => by simp [σ]
          h₁ := Pi.hom_ext _ _ fun i => by simp [σ]
          rel := by
            ext _ _ ⟨⟨_, hx⟩, _⟩
            simp at hx }
    have h (a : S ⟶ Y.obj m) := (HomotopyClass.mk_comp_congr_right a hr).trans
      (congrArg HomotopyClass.mk (Category.comp_id a))
    refine (h f).symm.trans (Eq.trans ?_ (h g))
    rw [← Category.assoc, ← Category.assoc]
    exact HomotopyClass.mk_comp_congr_left e r
  · intro c
    choose f hf using fun i => HomotopyClass.mk_surjective (c i)
    refine ⟨HomotopyClass.mk (Pi.lift f ≫ r), funext fun i => Eq.trans ?_ (hf i)⟩
    have h := HomotopyClass.mk_comp_congr_left (HomotopyClass.mk_comp_congr_right (Pi.lift f) hr')
      (Pi.π _ i)
    exact (by simpa using h :
      HomotopyClass.mk ((Pi.lift f ≫ r) ≫ Y.map _) = HomotopyClass.mk (f i))

/-- If the component of `Y⟨1⟩` named by `0` has fillers in dimension `n`, then so has every
component named by an integer. -/
theorem exists_extension_of_component (θ : integerTuples ⟶ Y ⋙ SSet.π₀Functor) {n : ℕ}
    (h : Fills (componentsSubcomplex (Y.obj (1 : ℕ)) {θ.app (1 : ℕ) (0 : Fin 1 → ℤ)}) n)
    (a : Fin 1 → ℤ) (f : (∂Δ[n] : SSet.{0}) ⟶ Y.obj (1 : ℕ))
    (hf : ∀ v, SSet.π₀.mk (f.app (op ⦋0⦌) v) = θ.app (1 : ℕ) a) :
    ∃ g : Δ[n] ⟶ Y.obj (1 : ℕ), ∂Δ[n].ι ≫ g = f := by
  have hA := bijective_components_classes hK hY
  let c (S : SSet.{0}) (b : Fin 1 → ℤ) : (classes S Y).obj (1 : ℕ) := (constClasses S θ).app _ b
  have hc (S : SSet.{0}) (b b' : Fin 1 → ℤ) :
      GammaSetMonoid.add (hA S) (c S b) (c S b') = c S (b + b') :=
    (app_add bijective_components_integerTuples (hA S) (constClasses S θ) b b').symm.trans
      (congrArg (c S) (add_integerTuples b b'))
  obtain ⟨g, hg⟩ := HomotopyClass.mk_surjective
    (GammaSetMonoid.add (hA ∂Δ[n]) (HomotopyClass.mk f) (c ∂Δ[n] (-a)) : HomotopyClass _ _)
  have hv (v) : SSet.π₀.mk (g.app (op ⦋0⦌) v) = θ.app (1 : ℕ) (0 : Fin 1 → ℤ) := by
    let φ : Δ[0] ⟶ ∂Δ[n] := SSet.const v
    have e : HomotopyClass.mk (φ ≫ f) = c Δ[0] a :=
      (congrArg HomotopyClass.mk (SSet.const_comp v f)).trans (congrArg (constClass Δ[0]) (hf v))
    exact constClass_injective ((congrArg HomotopyClass.mk (SSet.const_comp v g)).symm.trans
      ((congrArg (HomotopyClass.precomp φ _) hg).trans
        ((app_add (hA _) (hA _) (restrictClasses φ Y) _ _).trans
          ((congrArg₂ (GammaSetMonoid.add (hA _)) e (restrictClasses_constClasses φ θ (-a))).trans
            ((hc _ _ _).trans (congrArg (c _) (add_neg_cancel a)))))))
  obtain ⟨G, hG⟩ := h (SSet.Subcomplex.lift g (range_le_of_vertices hv))
  obtain ⟨F, hF⟩ := HomotopyClass.mk_surjective (GammaSetMonoid.add (hA Δ[n])
    (HomotopyClass.mk (G ≫ (componentsSubcomplex _ _).ι)) (c Δ[n] a) : HomotopyClass _ _)
  have e : HomotopyClass.mk (∂Δ[n].ι ≫ F) = HomotopyClass.mk f := by
    let := GammaSetMonoid.addCommMonoid (hA ∂Δ[n])
    have e₁ : HomotopyClass.mk (∂Δ[n].ι ≫ G ≫ (componentsSubcomplex _ _).ι) =
        GammaSetMonoid.add (hA ∂Δ[n]) (HomotopyClass.mk f) (c ∂Δ[n] (-a)) := by
      rw [← Category.assoc, hG, SSet.Subcomplex.lift_ι]
      exact hg
    refine (congrArg (HomotopyClass.precomp ∂Δ[n].ι _) hF).trans
      ((app_add (hA _) (hA _) (restrictClasses ∂Δ[n].ι Y) _ _).trans
        ((congrArg₂ (GammaSetMonoid.add (hA _)) e₁
          (restrictClasses_constClasses ∂Δ[n].ι θ a)).trans ?_))
    refine (add_assoc (G := (classes ∂Δ[n] Y).obj (1 : ℕ)) (HomotopyClass.mk f) _ _).trans ?_
    refine (congrArg _ ((hc _ _ _).trans ((congrArg (c _) ((neg_add_cancel a).trans
      zero_integerTuples.symm)).trans (app_zero _ (hA _) (constClasses _ θ))))).trans ?_
    exact add_zero (M := (classes ∂Δ[n] Y).obj (1 : ℕ)) (HomotopyClass.mk f)
  have := hK
  exact (exists_comp_eq_of_homotopyClass_eq ∂Δ[n].ι e).1 ⟨F, rfl⟩

/-- If the component of a special `Γ`-space named by `0` has fillers in dimension `n`, then so has
every component named by a tuple of integers. -/
theorem fills_powersFamily (θ : integerTuples ⟶ Y ⋙ SSet.π₀Functor) {n : ℕ}
    (h : Fills ((powersFamily θ).obj (Tuples.one 0)) n) (e : integerTuples.Elements) :
    Fills ((powersFamily θ).obj e) n := by
  obtain ⟨m, a⟩ := e
  change ℕ at m
  change Fin m → ℤ at a
  change Fills (componentsSubcomplex (Y.obj m) {θ.app m a}) n
  intro f
  obtain _ | n := n
  · obtain ⟨y, hy⟩ := SSet.π₀.mk_surjective (θ.app m a)
    exact ⟨SSet.const ⟨y, mem_componentsSubcomplex_zero.2 hy⟩, SSet.boundary.hom_ext₀⟩
  have := hK
  have := kanComplex_power (Y.obj (1 : ℕ)) m
  obtain ⟨r, hr, -⟩ := (hY m).exists_homotopyInverse
  let f' := f ≫ (componentsSubcomplex (Y.obj m) {θ.app m a}).ι
  have hf' (v) : SSet.π₀.mk (f'.app (op ⦋0⦌) v) = θ.app m a :=
    mem_componentsSubcomplex_zero.1 (f.app _ v).2
  choose b hb using fun i : Fin m => exists_extension_of_component hK hY θ h (fun _ => a i)
    (f' ≫ Y.map (SegalGamma.segalMorphism m i)) fun v =>
      (congrArg (SSet.mapπ₀ (Y.map (SegalGamma.segalMorphism m i))) (hf' v)).trans
        ((NatTrans.naturality_apply θ (SegalGamma.segalMorphism m i) a).symm.trans
          (congrArg (θ.app (1 : ℕ)) (map_segalMorphism a i)))
  have e : ∂Δ[n + 1].ι ≫ Pi.lift b =
      f' ≫ Pi.lift fun β => Y.map (SegalGamma.segalMorphism m β) := Pi.hom_ext _ _ fun i =>
    ((Category.assoc _ _ _).trans ((congrArg (∂Δ[n + 1].ι ≫ ·) (Pi.lift_π b i)).trans
      (hb i))).trans ((Category.assoc _ _ _).trans (congrArg (f' ≫ ·) (Pi.lift_π
        (fun β : Fin m => Y.map (SegalGamma.segalMorphism m β)) i))).symm
  have e' : HomotopyClass.mk ((∂Δ[n + 1].ι ≫ Pi.lift b) ≫ r) = HomotopyClass.mk f' :=
    ((congrArg (fun t => HomotopyClass.mk (t ≫ r)) e).trans
      (congrArg HomotopyClass.mk (Category.assoc _ _ _))).trans
        ((HomotopyClass.mk_comp_congr_right f' hr).trans
          (congrArg HomotopyClass.mk (Category.comp_id f')))
  obtain ⟨g, hg⟩ := (exists_comp_eq_of_homotopyClass_eq ∂Δ[n + 1].ι e').1
    ⟨Pi.lift b ≫ r, (Category.assoc _ _ _).symm⟩
  have hv (v : Δ[n + 1] _⦋0⦌) : SSet.π₀.mk (g.app (op ⦋0⦌) v) = θ.app m a := by
    have hv : v ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
      rw [SSet.boundary_obj_eq_univ 0 (n + 1)]
      trivial
    exact (congrArg SSet.π₀.mk congr(($hg).app (op ⦋0⦌) ⟨v, hv⟩)).trans (hf' ⟨v, hv⟩)
  refine ⟨SSet.Subcomplex.lift g (range_le_of_vertices hv), ?_⟩
  rw [← cancel_mono (componentsSubcomplex (Y.obj m) {θ.app m a}).ι, Category.assoc,
    SSet.Subcomplex.lift_ι, hg]

end FurtherProofs.WittPowers

end
