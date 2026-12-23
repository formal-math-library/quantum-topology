/-
Maps of Γ-spaces into the Γ-space of a spectrum.
-/
import Canon.Published2.RepresentableGamma

/-!
# Maps of Γ-spaces into the Γ-space of a spectrum

The maps of Γ-spaces from `A` to the Γ-space of an Ω-spectrum `K` correspond to the coherent maps of
spectra from the spectrum of `A` to `K`.

## Main definitions

* `Published2.RepresentableGamma.homEquiv`: the correspondence.
-/

universe u

open CategoryTheory HigherCat Opposite CobordismProgram MonoidalCategory CartesianMonoidalCategory
  Simplicial

noncomputable section

namespace Published2.RepresentableGamma

variable {A : SegalGamma ⥤ SSet.{u}} {K : SSet.Spectrum.OmegaSpectrum.{u}}

/-- The simplex of `A` at `⟨m⟩` given by a simplex `a` of `A` at `⟨r⟩`, a pointed map from `⟨r⟩` to
`⟨m⟩` and a face or degeneracy. -/
def act {r : SegalGamma} {k : SimplexCategoryᵒᵖ} (a : (A.obj r).obj k)
    (p : SegalGamma × SimplexCategoryᵒᵖ) (f : ((gammaSpace.{u}.obj (op r)).obj p.1).obj p.2)
    (κ : (SSet.stdSimplex.{u}.obj k.unop).obj p.2) : (A.obj p.1).obj p.2 :=
  (A.map f.down).app p.2 ((A.obj r).map (SSet.stdSimplex.objEquiv κ).op a)

/-- The images of a simplex under all maps are natural. -/
theorem act_map {r : SegalGamma} {k : SimplexCategoryᵒᵖ} (a : (A.obj r).obj k)
    {p q : SegalGamma × SimplexCategoryᵒᵖ} (g : p ⟶ q)
    (f : ((gammaSpace.{u}.obj (op r)).obj p.1).obj p.2)
    (κ : (SSet.stdSimplex.{u}.obj k.unop).obj p.2) :
    (Functor.uncurry.obj A).map g (act a p f κ) =
      act a q ((Functor.uncurry.obj (gammaSpace.obj (op r))).map g f)
        ((SSet.stdSimplex.obj k.unop).map g.2 κ) := by
  have h : (A.obj r).map (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj k.unop).map g.2 κ)).op a =
      (A.obj r).map g.2 ((A.obj r).map (SSet.stdSimplex.objEquiv κ).op a) :=
    ConcreteCategory.congr_hom ((A.obj r).map_comp (SSet.stdSimplex.objEquiv κ).op g.2) a
  change (A.obj q.1).map g.2 ((A.map g.1).app p.2 ((A.map f.down).app p.2 _)) =
    (A.map (f.down ≫ g.1)).app q.2 ((A.obj r).map _ a)
  rw [h, A.map_comp]
  exact (NatTrans.naturality_apply (A.map f.down ≫ A.map g.1) g.2 _).symm

/-- The map to the spectrum of `A` given by a simplex of `A` at `⟨r⟩` of degree `k`. -/
def classify {r : SegalGamma} {k : SimplexCategoryᵒᵖ} (a : (A.obj r).obj k) (n : ℕ) :
    (spectrum.obj (op r)).X n ⊗ SSet.stdSimplex.obj k.unop ⟶ (deloopingSpectrumSSet A).X n where
  app l := ↾fun p => Quot.map (Option.map fun f => act a ((sphereIndex n).obj l, l) f p.2) (by
    rintro _ _ ⟨rfl, x, rfl⟩
    exact ⟨rfl, act a ((0 : ℕ), l) x p.2, congrArg some (ConcreteCategory.congr_hom
      (congrArg (fun t => t.app l) (A.map_comp x.down (fromZero ((sphereIndex n).obj l)))) _)⟩) p.1
  naturality l l' θ := by
    ext ⟨⟨_ | f⟩, κ⟩
    · rfl
    · exact congrArg (fun x => Quot.mk _ (some x)) (act_map a
        (((sphereIndex n).map θ, θ) : ((sphereIndex n).obj l, l) ⟶ ((sphereIndex n).obj l', l'))
        f κ).symm

/-- The map to the spectrum of `A` commutes with the structure maps. -/
theorem classify_σ {r : SegalGamma} {k : SimplexCategoryᵒᵖ} (a : (A.obj r).obj k) (n : ℕ)
    {l : SimplexCategoryᵒᵖ} (x : ((spectrum.obj (op r)).X n).obj l)
    (κ : (SSet.stdSimplex.{u}.obj k.unop).obj l) (e : (Δ[1] : SSet.{u}).obj l) :
    (classify a (n + 1)).app l (((spectrum.obj (op r)).σ n).app l (x, e), κ) =
      ((deloopingSpectrumSSet A).σ n).app l ((classify a n).app l (x, κ), e) := by
  obtain ⟨_ | f⟩ := x
  · rfl
  · refine congrArg (fun x => Quot.mk _ (some x)) ((act_map a
      ((sliceMap n e, 𝟙 l) : ((sphereIndex n).obj l, l) ⟶ ((sphereIndex (n + 1)).obj l, l))
      f κ).trans ?_).symm
    rw [(SSet.stdSimplex.obj k.unop).map_id]
    rfl

/-- A coherent map out of the spectrum of `A` gives, for every simplex of `A` at `⟨r⟩`, a coherent
map out of the spectrum of `Γ^r`. -/
def pull (ψ : CoherentSpectrumMap (deloopingSpectrumSSet A) K.obj (𝟙_ SSet.{u})) {r : SegalGamma}
    {k : SimplexCategoryᵒᵖ} (a : (A.obj r).obj k) :
    CoherentSpectrumMap (spectrum.obj (op r)) K.obj (SSet.stdSimplex.obj k.unop) :=
  CoherentSpectrumMap.ofApply
    (fun n => lift (classify a n) (toUnit _) ≫ ψ.app n)
    (fun n => lift (lift (lift ((fst _ _ ≫ fst _ _) ≫ classify a n) (toUnit _))
      (fst _ _ ≫ snd _ _)) (snd _ _) ≫ ψ.homotopy n)
    (fun n l _ => ψ.app_base_apply n l PUnit.unit)
    (fun n l x κ e => (ψ.homotopy_zero_apply n l _ PUnit.unit e).trans
      (congrArg (fun y => (ψ.app (n + 1)).app l (y, PUnit.unit)) (classify_σ a n x κ e).symm))
    (fun n l _ _ e => ψ.homotopy_one_apply n l _ PUnit.unit e)
    (fun n l _ e h => ψ.homotopy_base_apply n l PUnit.unit e h)
    (fun n l _ _ _ h he => ψ.homotopy_boundary_apply n l _ PUnit.unit he h)

/-- The map given by a face or degeneracy of a simplex of `A`. -/
theorem classify_face {r : SegalGamma} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (a : (A.obj r).obj k) (n : ℕ) {l : SimplexCategoryᵒᵖ} (x : ((spectrum.obj (op r)).X n).obj l)
    (κ : (SSet.stdSimplex.{u}.obj k'.unop).obj l) :
    (classify ((A.obj r).map θ a) n).app l (x, κ) =
      (classify a n).app l (x, (SSet.stdSimplex.map θ.unop).app l κ) := by
  obtain ⟨_ | f⟩ := x
  · rfl
  · exact congrArg (fun y => Quot.mk _ (some ((A.map f.down).app l y)))
      (ConcreteCategory.congr_hom ((A.obj r).map_comp θ (SSet.stdSimplex.objEquiv κ).op) a).symm

/-- The map given by the image of a simplex of `A` under a map of `Γ`. -/
theorem classify_gamma {r r' : SegalGamma} (f : r ⟶ r') {k : SimplexCategoryᵒᵖ}
    (a : (A.obj r).obj k) (n : ℕ) {l : SimplexCategoryᵒᵖ} (x : ((spectrum.obj (op r')).X n).obj l)
    (κ : (SSet.stdSimplex.{u}.obj k.unop).obj l) :
    (classify ((A.map f).app k a) n).app l (x, κ) =
      (classify a n).app l (((spectrum.map f.op).app n).app l x, κ) := by
  obtain ⟨_ | g⟩ := x
  · rfl
  · refine congrArg (fun y => Quot.mk _ (some y)) ?_
    change (A.map g.down).app l ((A.obj r').map _ ((A.map f).app k a)) =
      (A.map (f ≫ g.down)).app l ((A.obj r).map _ a)
    rw [A.map_comp, ← NatTrans.naturality_apply]
    rfl

/-- The map of Γ-spaces given by a coherent map out of the spectrum of `A`. -/
def ofCoherent (ψ : CoherentSpectrumMap (deloopingSpectrumSSet A) K.obj (𝟙_ SSet.{u})) :
    A ⟶ mapping.obj K where
  app r :=
    { app := fun k => ↾fun a => pull ψ a
      naturality := fun k k' θ => by
        ext a
        exact CoherentSpectrumMap.ext_apply
          (fun n l x κ => congrArg (fun y => (ψ.app n).app l (y, PUnit.unit))
            (classify_face θ a n x κ))
          fun n l x κ e h => congrArg (fun y => (ψ.homotopy n).app l (((y, PUnit.unit), e), h))
            (classify_face θ a n x κ) }
  naturality r r' f := by
    ext k a
    exact CoherentSpectrumMap.ext_apply
      (fun n l x κ => congrArg (fun y => (ψ.app n).app l (y, PUnit.unit))
        (classify_gamma f a n x κ))
      fun n l x κ e h => congrArg (fun y => (ψ.homotopy n).app l (((y, PUnit.unit), e), h))
        (classify_gamma f a n x κ)

variable (φ : A ⟶ mapping.obj K)

/-- The coherent map out of the spectrum of `Γ^r` that a map of Γ-spaces gives at a simplex. -/
abbrev member {r : SegalGamma} {k : SimplexCategoryᵒᵖ} (a : (A.obj r).obj k) :
    CoherentSpectrumMap (spectrum.obj (op r)) K.obj (SSet.stdSimplex.obj k.unop) :=
  (φ.app r).app k a

/-- The members of a map of Γ-spaces are natural in the simplex and the pointed set. -/
theorem member_act {r : SegalGamma} {k : SimplexCategoryᵒᵖ} (a : (A.obj r).obj k)
    (p : SegalGamma × SimplexCategoryᵒᵖ) (f : ((gammaSpace.{u}.obj (op r)).obj p.1).obj p.2)
    (κ : (SSet.stdSimplex.{u}.obj k.unop).obj p.2) :
    member φ (act a p f κ) = CoherentSpectrumMap.source (spectrum.map f.down.op)
      ((member φ a).precomp (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv κ))) := by
  have h1 := NatTrans.naturality_apply (φ.app r) (SSet.stdSimplex.objEquiv κ).op a
  have h2 := ConcreteCategory.congr_hom (congrArg (fun t => t.app p.2) (φ.naturality f.down))
    ((A.obj r).map (SSet.stdSimplex.objEquiv κ).op a)
  exact h2.trans (congrArg (CoherentSpectrumMap.source (spectrum.map f.down.op)) h1)

/-- The simplex of the spectrum of `Γ^r` given by the identity of `⟨r⟩ = S^n`. -/
def generic (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    ((spectrum.{u}.obj (op ((sphereIndex n).obj k))).X n).obj k :=
  Quot.mk _ (some ⟨𝟙 _⟩)

/-- A pair of a pointed map and a face comes from the identities. -/
theorem generic_act {r : SegalGamma} {k : SimplexCategoryᵒᵖ} (n : ℕ) {l : SimplexCategoryᵒᵖ}
    (f : ((gammaSpace.{u}.obj (op r)).obj ((sphereIndex n).obj l)).obj l)
    (κ : (SSet.stdSimplex.{u}.obj k.unop).obj l) :
    ((((spectrum.map f.down.op).app n).app l (generic n l),
      (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv κ)).app l
        (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop))) :
      ((spectrum.obj (op r)).X n ⊗ SSet.stdSimplex.obj k.unop).obj l) = (Quot.mk _ (some f), κ) :=
  Prod.ext (congrArg (fun g => Quot.mk _ (some g)) (ULift.ext _ f (Category.comp_id f.down)))
    ((congrArg SSet.stdSimplex.objEquiv.symm (Category.id_comp _)).trans
      (SSet.stdSimplex.objEquiv.symm_apply_apply κ))

/-- The values of the members are values at the identities. -/
theorem app_act {r : SegalGamma} {k : SimplexCategoryᵒᵖ} (a : (A.obj r).obj k) (n : ℕ)
    {l : SimplexCategoryᵒᵖ} (f : ((gammaSpace.{u}.obj (op r)).obj ((sphereIndex n).obj l)).obj l)
    (κ : (SSet.stdSimplex.{u}.obj k.unop).obj l) :
    ((member φ (act a ((sphereIndex n).obj l, l) f κ)).app n).app l
        (generic n l, SSet.stdSimplex.objEquiv.symm (𝟙 l.unop)) =
      ((member φ a).app n).app l (Quot.mk _ (some f), κ) := by
  rw [member_act]
  exact congrArg (((member φ a).app n).app l) (generic_act n f κ)

/-- The homotopies of the members are homotopies at the identities. -/
theorem homotopy_act {r : SegalGamma} {k : SimplexCategoryᵒᵖ} (a : (A.obj r).obj k) (n : ℕ)
    {l : SimplexCategoryᵒᵖ} (f : ((gammaSpace.{u}.obj (op r)).obj ((sphereIndex n).obj l)).obj l)
    (κ : (SSet.stdSimplex.{u}.obj k.unop).obj l) (e h : (Δ[1] : SSet.{u}).obj l) :
    ((member φ (act a ((sphereIndex n).obj l, l) f κ)).homotopy n).app l
        (((generic n l, SSet.stdSimplex.objEquiv.symm (𝟙 l.unop)), e), h) =
      ((member φ a).homotopy n).app l (((Quot.mk _ (some f), κ), e), h) := by
  rw [member_act]
  exact congrArg (fun y => ((member φ a).homotopy n).app l ((y, e), h)) (generic_act n f κ)

/-- With no face the image of a simplex is that under the pointed map. -/
theorem act_generic {r m : SegalGamma} {k : SimplexCategoryᵒᵖ} (a : (A.obj r).obj k) (f : r ⟶ m) :
    act a (m, k) ⟨f⟩ (SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)) = (A.map f).app k a :=
  congrArg ((A.map f).app k) (ConcreteCategory.congr_hom ((A.obj r).map_id k) a)

/-- The pointed map from `⟨0⟩` is the base point of the spectrum of `Γ^0`. -/
theorem mk_fromZero (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    (Quot.mk _ (some ⟨fromZero ((sphereIndex n).obj k)⟩) :
      ((spectrum.{u}.obj (op ((0 : ℕ) : SegalGamma))).X n).obj k) =
      CoherentSpectrumMap.baseAt (spectrum.obj (op ((0 : ℕ) : SegalGamma))) n k :=
  Quot.sound ⟨rfl, ⟨𝟙 _⟩, congrArg some (ULift.ext _ _ (Category.id_comp _).symm)⟩

/-- The value of the coherent map of a map of Γ-spaces at a level. -/
def levelValue (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : ((deloopingSpectrumSSet A).X n).obj k) : (K.obj.X n).obj k :=
  Quot.lift (fun o : Option ((A.obj ((sphereIndex n).obj k)).obj k) =>
    o.elim (CoherentSpectrumMap.baseAt K.obj n k) fun a => ((member φ a).app n).app k
      (generic n k, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop))) (by
    rintro _ _ ⟨rfl, x, rfl⟩
    exact (congrArg (fun b => ((member φ b).app n).app k
        (generic n k, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop))) (act_generic x _)).symm.trans
      ((app_act φ x n ⟨fromZero ((sphereIndex n).obj k)⟩
        (SSet.stdSimplex.objEquiv.symm (𝟙 k.unop))).trans
      ((congrArg (fun y => ((member φ x).app n).app k (y, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)))
        (mk_fromZero n k)).trans (CoherentSpectrumMap.app_base_apply _ n k _)))) x

/-- The value of the homotopies of the coherent map of a map of Γ-spaces. -/
def homotopyValue (n : ℕ) (k : SimplexCategoryᵒᵖ) (e h : (Δ[1] : SSet.{u}).obj k)
    (x : ((deloopingSpectrumSSet A).X n).obj k) : (K.obj.X (n + 1)).obj k :=
  Quot.lift (fun o : Option ((A.obj ((sphereIndex n).obj k)).obj k) =>
    o.elim (CoherentSpectrumMap.baseAt K.obj (n + 1) k) fun a => ((member φ a).homotopy n).app k
      (((generic n k, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)), e), h)) (by
    rintro _ _ ⟨rfl, x, rfl⟩
    exact (congrArg (fun b => ((member φ b).homotopy n).app k
        (((generic n k, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)), e), h))
          (act_generic x _)).symm.trans
      ((homotopy_act φ x n ⟨fromZero ((sphereIndex n).obj k)⟩
        (SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)) e h).trans
      ((congrArg (fun y => ((member φ x).homotopy n).app k
        (((y, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)), e), h)) (mk_fromZero n k)).trans
        (CoherentSpectrumMap.homotopy_base_apply _ n k _ e h)))) x

/-- On the image of a simplex of `A` the value is that of its member. -/
theorem levelValue_classify {r : SegalGamma} {k : SimplexCategoryᵒᵖ} (a : (A.obj r).obj k) (n : ℕ)
    {l : SimplexCategoryᵒᵖ} (x : ((spectrum.obj (op r)).X n).obj l)
    (κ : (SSet.stdSimplex.{u}.obj k.unop).obj l) :
    levelValue φ n l ((classify a n).app l (x, κ)) = ((member φ a).app n).app l (x, κ) := by
  obtain ⟨_ | f⟩ := x
  · exact (CoherentSpectrumMap.app_base_apply _ n l κ).symm
  · exact app_act φ a n f κ

/-- On the image of a simplex of `A` the value of the homotopy is that of its member. -/
theorem homotopyValue_classify {r : SegalGamma} {k : SimplexCategoryᵒᵖ} (a : (A.obj r).obj k)
    (n : ℕ) {l : SimplexCategoryᵒᵖ} (x : ((spectrum.obj (op r)).X n).obj l)
    (κ : (SSet.stdSimplex.{u}.obj k.unop).obj l) (e h : (Δ[1] : SSet.{u}).obj l) :
    homotopyValue φ n l e h ((classify a n).app l (x, κ)) =
      ((member φ a).homotopy n).app l (((x, κ), e), h) := by
  obtain ⟨_ | f⟩ := x
  · exact (CoherentSpectrumMap.homotopy_base_apply _ n l κ e h).symm
  · exact homotopy_act φ a n f κ e h

/-- Every simplex of the spectrum of `A` other than the base point comes from a simplex of the
spectrum of some `Γ^r`. -/
theorem exists_classify_eq (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : ((deloopingSpectrumSSet A).X n).obj k) :
    x = CoherentSpectrumMap.baseAt (deloopingSpectrumSSet A) n k ∨
    ∃ (r : SegalGamma) (a : (A.obj r).obj k) (y : ((spectrum.obj (op r)).X n).obj k),
      (classify a n).app k (y, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)) = x := by
  obtain ⟨_ | a⟩ := x
  · exact Or.inl rfl
  · have h : act (A := A) (r := (sphereIndex n).obj k) (k := k) a ((sphereIndex n).obj k, k) ⟨𝟙 _⟩
        (SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)) = a := by
      rw [act_generic, A.map_id]
      rfl
    exact Or.inr ⟨_, a, generic n k, congrArg (fun b => Quot.mk _ (some b)) h⟩

/-- The images of the simplices of the spectrum of `Γ^r` are natural. -/
theorem classify_map {r : SegalGamma} {k : SimplexCategoryᵒᵖ} (a : (A.obj r).obj k) (n : ℕ)
    {l l' : SimplexCategoryᵒᵖ} (θ : l ⟶ l') (x : ((spectrum.obj (op r)).X n).obj l)
    (κ : (SSet.stdSimplex.{u}.obj k.unop).obj l) :
    ((deloopingSpectrumSSet A).X n).map θ ((classify a n).app l (x, κ)) =
      (classify a n).app l' (((spectrum.obj (op r)).X n).map θ x,
        (SSet.stdSimplex.obj k.unop).map θ κ) := by
  obtain ⟨_ | f⟩ := x
  · rfl
  · exact congrArg (fun x => Quot.mk _ (some x)) (act_map a
      (((sphereIndex n).map θ, θ) : ((sphereIndex n).obj l, l) ⟶ ((sphereIndex n).obj l', l'))
      f κ)

/-- The maps of the levels are natural. -/
theorem app_map {E F : SSet.Spectrum.{u}} {L : SSet.{u}} (c : CoherentSpectrumMap E F L) (n : ℕ)
    {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (x : (E.X n).obj k) (κ : L.obj k) :
    (c.app n).app l ((E.X n).map θ x, L.map θ κ) = (F.X n).map θ ((c.app n).app k (x, κ)) :=
  NatTrans.naturality_apply (c.app n) θ ((x, κ) : (E.X n ⊗ L).obj k)

/-- The homotopies are natural. -/
theorem homotopy_map {E F : SSet.Spectrum.{u}} {L : SSet.{u}} (c : CoherentSpectrumMap E F L)
    (n : ℕ) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (x : (E.X n).obj k) (κ : L.obj k)
    (e h : (Δ[1] : SSet.{u}).obj k) :
    (c.homotopy n).app l ((((E.X n).map θ x, L.map θ κ), (Δ[1] : SSet.{u}).map θ e),
      (Δ[1] : SSet.{u}).map θ h) = (F.X (n + 1)).map θ ((c.homotopy n).app k (((x, κ), e), h)) :=
  NatTrans.naturality_apply (c.homotopy n) θ
    ((((x, κ), e), h) : (((E.X n ⊗ L) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k)

/-- The values at a level are natural. -/
theorem levelValue_map (n : ℕ) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (x : ((deloopingSpectrumSSet A).X n).obj k) :
    levelValue φ n l (((deloopingSpectrumSSet A).X n).map θ x) =
      (K.obj.X n).map θ (levelValue φ n k x) := by
  obtain rfl | ⟨r, a, y, rfl⟩ := exists_classify_eq n k x
  · exact NatTrans.naturality_apply (K.obj.base n) θ PUnit.unit
  · rw [classify_map, levelValue_classify, levelValue_classify, app_map]

/-- The values of the homotopies are natural. -/
theorem homotopyValue_map (n : ℕ) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (e h : (Δ[1] : SSet.{u}).obj k) (x : ((deloopingSpectrumSSet A).X n).obj k) :
    homotopyValue φ n l ((Δ[1] : SSet.{u}).map θ e) ((Δ[1] : SSet.{u}).map θ h)
        (((deloopingSpectrumSSet A).X n).map θ x) =
      (K.obj.X (n + 1)).map θ (homotopyValue φ n k e h x) := by
  obtain rfl | ⟨r, a, y, rfl⟩ := exists_classify_eq n k x
  · exact NatTrans.naturality_apply (K.obj.base (n + 1)) θ PUnit.unit
  · rw [classify_map, homotopyValue_classify, homotopyValue_classify, homotopy_map]

/-- The coherent map out of the spectrum of `A` that a map of Γ-spaces gives. -/
def toCoherent : CoherentSpectrumMap (deloopingSpectrumSSet A) K.obj (𝟙_ SSet.{u}) :=
  CoherentSpectrumMap.ofApply
    (fun n =>
      { app := fun k => ↾fun p => levelValue φ n k p.1
        naturality := fun k l θ => by
          ext ⟨x, _⟩
          exact levelValue_map φ n θ x })
    (fun n =>
      { app := fun k => ↾fun p => homotopyValue φ n k p.1.2 p.2 p.1.1.1
        naturality := fun k l θ => by
          ext ⟨⟨⟨x, _⟩, e⟩, h⟩
          exact homotopyValue_map φ n θ e h x })
    (fun n l _ => rfl)
    (fun n l x _ e => by
      obtain rfl | ⟨r, a, y, rfl⟩ := exists_classify_eq n l x
      · rfl
      · exact (homotopyValue_classify φ a n y _ e (intervalEnd 0 l)).trans
          ((CoherentSpectrumMap.homotopy_zero_apply _ n l y _ e).trans
          ((levelValue_classify φ a (n + 1) _ _).symm.trans
            (congrArg (levelValue φ (n + 1) l) (classify_σ a n y _ e)))))
    (fun n l x _ e => by
      obtain rfl | ⟨r, a, y, rfl⟩ := exists_classify_eq n l x
      · exact (CoherentSpectrumMap.σ_base_apply K.obj n l e).symm
      · exact (homotopyValue_classify φ a n y _ e (intervalEnd 1 l)).trans
          ((CoherentSpectrumMap.homotopy_one_apply _ n l y _ e).trans
            (congrArg (fun z => (K.obj.σ n).app l (z, e)) (levelValue_classify φ a n y _).symm)))
    (fun n l _ e h => rfl)
    (fun n l x _ e h he => by
      obtain rfl | ⟨r, a, y, rfl⟩ := exists_classify_eq n l x
      · rfl
      · exact (homotopyValue_classify φ a n y _ e h).trans
          (CoherentSpectrumMap.homotopy_boundary_apply _ n l y _ he h))

/-- **The adjunction.**  The maps of Γ-spaces from `A` to the Γ-space of an Ω-spectrum `K` are the
coherent maps of spectra from the spectrum of `A` to `K`. -/
def homEquiv : (A ⟶ mapping.obj K) ≃
    CoherentSpectrumMap (deloopingSpectrumSSet A) K.obj (𝟙_ SSet.{u}) where
  toFun := toCoherent
  invFun := ofCoherent
  left_inv φ := by
    ext r k a
    exact CoherentSpectrumMap.ext_apply (fun n l x κ => levelValue_classify φ a n x κ)
      fun n l x κ e h => homotopyValue_classify φ a n x κ e h
  right_inv ψ := by
    refine CoherentSpectrumMap.ext_apply (fun n l x _ => ?_) fun n l x _ e h => ?_
    · obtain rfl | ⟨r, a, y, rfl⟩ := exists_classify_eq n l x
      · exact (CoherentSpectrumMap.app_base_apply ψ n l _).symm
      · exact levelValue_classify (ofCoherent ψ) a n y _
    · obtain rfl | ⟨r, a, y, rfl⟩ := exists_classify_eq n l x
      · exact (CoherentSpectrumMap.homotopy_base_apply ψ n l _ e h).symm
      · exact homotopyValue_classify (ofCoherent ψ) a n y _ e h

end Published2.RepresentableGamma
