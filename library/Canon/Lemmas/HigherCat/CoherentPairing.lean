/-
Restriction of homotopy coherent natural transformations along a pairing of diagrams.
-/
import Canon.HigherCat.MonoidalFunAction

/-!
# Homotopy coherent natural transformations and pairings of diagrams

A pairing of a diagram `F` of simplicial sets with a simplicial set `S` into a diagram `F'` is
a family of maps `F(d) × S ⟶ F'(d)`, natural in `d`. It turns a homotopy coherent natural
transformation `Z` out of `F'` into a family, parametrised by `S`, of transformations out of
`F`: the simplex `s` of `S` gives the transformation `x ↦ Z (ι (x, s))`. This is a map of
simplicial sets from `S` to the simplicial set of transformations out of `F`, and when a
simplicial group acts on `F` and on `S` and the pairing does not change when the group acts
on both of its arguments, this map is equivariant.

## Main definitions

* `HigherCat.CoherentFamily.pair ι β φ`: the family `φ` restricted along the pairing `ι` and
  the map `β` from the parameter object to `S`.
* `HigherCat.coherentNat.pair ι hι`: the map from the product of the transformations out of
  `F'` with `S` to the transformations out of `F`.
* `HigherCat.coherentNat.restrict ι hι Z`: its restriction to a vertex `Z`, a map from `S`.
* `HigherCat.pairKeep R ι`: the pairing `ι` extended to the products with a diagram `R`.
* `HigherCat.symmMonoidalFun.restrict j hmap happ Z`: the restriction of a symmetric monoidal
  functor `Z` along a pairing `j` of two functors from Segal's category `Γ` to n-uple
  simplicial spaces, a map from `S` to the space of symmetric monoidal functors.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

section Twist

variable {P P' : SSet.{u}} (S A : SSet.{u}) {K : SSet.{u}}

/-- The map `(x, a, k) ↦ (ι (x, β k), a, k)` from `P × A × K` to `P' × A × K` attached to a
pairing `ι : P × S ⟶ P'` and a map `β : K ⟶ S`. -/
def pairTwist (ι : P ⊗ S ⟶ P') (β : K ⟶ S) : P ⊗ A ⊗ K ⟶ P' ⊗ A ⊗ K :=
  lift (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ β) ≫ ι) (snd _ _)

/-- The value of the twist on a simplex. -/
theorem pairTwist_app (ι : P ⊗ S ⟶ P') (β : K ⟶ S) (c : SimplexCategoryᵒᵖ)
    (x : (P ⊗ A ⊗ K).obj c) :
    (pairTwist S A ι β).app c x = (ι.app c (x.1, β.app c x.2.2), x.2) :=
  rfl

/-- A map of the first coordinates that is compatible with two pairings commutes with their
twists. -/
theorem whiskerRight_pairTwist {Q Q' : SSet.{u}} (ι : P ⊗ S ⟶ P') (ι' : Q ⊗ S ⟶ Q')
    (f : P ⟶ Q) (f' : P' ⟶ Q') (h : f ▷ S ≫ ι' = ι ≫ f') (β : K ⟶ S) :
    f ▷ (A ⊗ K) ≫ pairTwist S A ι' β = pairTwist S A ι β ≫ f' ▷ (A ⊗ K) := by
  refine NatTrans.ext (funext fun c => ?_)
  ext x
  exact Prod.ext (congrArg (fun ψ => ψ.app c (x.1, β.app c x.2.2)) h) rfl

/-- A map of the middle coordinates commutes with the twists. -/
theorem whiskerLeft_whiskerRight_pairTwist {A' : SSet.{u}} (a : A ⟶ A') (ι : P ⊗ S ⟶ P')
    (β : K ⟶ S) :
    P ◁ (a ▷ K) ≫ pairTwist S A' ι β = pairTwist S A ι β ≫ P' ◁ (a ▷ K) :=
  rfl

/-- A reparametrisation of the last coordinate commutes with the twists. -/
theorem whiskerLeft_whiskerLeft_pairTwist {K' : SSet.{u}} (κ : K' ⟶ K) (ι : P ⊗ S ⟶ P')
    (β : K ⟶ S) :
    P ◁ (A ◁ κ) ≫ pairTwist S A ι β = pairTwist S A ι (κ ≫ β) ≫ P' ◁ (A ◁ κ) :=
  rfl

end Twist

section Family

variable {D : Type} [SmallCategory D] {F F' C : D ⥤ SSet.{u}} {S K : SSet.{u}}

/-- The restriction of a family of maps `F'(d₀) × Δ[n] × K ⟶ C(dₙ)` along a pairing
`ι d : F(d) × S ⟶ F'(d)` and a map `β : K ⟶ S`: the family of the maps
`(x, a, k) ↦ φ (ι (x, β k), a, k)` from `F(d₀) × Δ[n] × K`. -/
def CoherentFamily.pair (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d) (β : K ⟶ S)
    (φ : CoherentFamily F' C K) : CoherentFamily F C K :=
  fun n σ => pairTwist S Δ[n] (ι σ.left) β ≫ φ n σ

/-- The restriction of a coherent family along a natural pairing is coherent. -/
theorem CoherentFamily.IsCoherent.pair {ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d}
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f) (β : K ⟶ S)
    {φ : CoherentFamily F' C K} (h : φ.IsCoherent) : (φ.pair ι β).IsCoherent := by
  intro k n θ σ
  have e := whiskerRight_pairTwist S Δ[k] (ι σ.left) (ι (σ.obj (θ.toOrderHom 0)))
    (F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))))
    (F'.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))) (hι _ _ _) β
  exact (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _))))).trans (Category.assoc _ _ _)).trans
      (congrArg (pairTwist S Δ[k] (ι σ.left) β ≫ ·)
        ((Category.assoc _ _ _).trans (h k n θ σ)))

/-- Restriction along a pairing commutes with reparametrisation. -/
theorem CoherentFamily.pair_comap {K' : SSet.{u}} (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (κ : K' ⟶ K) (β : K ⟶ S) (φ : CoherentFamily F' C K) :
    (φ.pair ι β).comap κ = (φ.comap κ).pair ι (κ ≫ β) := by
  funext n σ
  simp only [CoherentFamily.pair, CoherentFamily.comap]
  rw [← Category.assoc, whiskerLeft_whiskerLeft_pairTwist, Category.assoc]

end Family

section Maps

variable {D : Type} [SmallCategory D] {F F' : D ⥤ SSet.{u}} {S : SSet.{u}}

/-- Restriction along a pairing and a simplex of `S`, read as a map from the standard
simplex, commutes with the simplicial operators. -/
theorem CoherentFamily.pair_yonedaEquiv_symm_map {C : D ⥤ SSet.{u}}
    (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d) {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ')
    (φ : CoherentFamily F' C (SSet.stdSimplex.obj Δ.unop)) (s : S.obj Δ) :
    (φ.comap (SSet.stdSimplex.map f.unop)).pair ι (SSet.yonedaEquiv.symm (S.map f s)) =
      (φ.pair ι (SSet.yonedaEquiv.symm s)).comap (SSet.stdSimplex.map f.unop) := by
  rw [CoherentFamily.pair_comap, SSet.yonedaEquiv_symm_naturality_left]
  rfl

/-- Restriction of homotopy coherent natural transformations along a natural pairing
`ι d : F(d) × S ⟶ F'(d)`: the map of simplicial sets from the product of the transformations
out of `F'` with `S` to the transformations out of `F` that sends a simplex `φ` and a simplex
`s` of the same dimension to the family `(x, a, k) ↦ φ (ι (x, s k), a, k)`, where `s` is read
as a map from the standard simplex to `S`. -/
def coherentNat.pair (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f) (C : D ⥤ SSet.{u}) :
    coherentNat F' C ⊗ S ⟶ coherentNat F C where
  app Δ := ↾fun p => ⟨p.1.1.pair ι (SSet.yonedaEquiv.symm p.2), p.1.2.pair hι _⟩
  naturality Δ Δ' f := by
    ext p
    exact Subtype.ext (CoherentFamily.pair_yonedaEquiv_symm_map ι f p.1.1 p.2)

/-- The restriction of one homotopy coherent natural transformation `Z` out of `F'` along a
natural pairing `ι d : F(d) × S ⟶ F'(d)`, as a map of simplicial sets from `S` to the
transformations out of `F`: a vertex `s` of `S` goes to the transformation
`x ↦ Z (ι (x, s))`. -/
def coherentNat.restrict (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f) {C : D ⥤ SSet.{u}}
    (Z : coherentNat F' C _⦋0⦌) : S ⟶ coherentNat F C :=
  lift (SSet.const Z) (𝟙 S) ≫ coherentNat.pair ι hι C

/-- A pairing `ι d : F(d) × S ⟶ F'(d)` of diagrams extended to the products with a diagram
`R`, which is kept: the maps `((x, r), s) ↦ (ι (x, s), r)`. -/
def pairKeep (R : D ⥤ SSet.{u}) (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d) (d : D) :
    (F ⊗ R).obj d ⊗ S ⟶ (F' ⊗ R).obj d :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ ι d) (fst _ _ ≫ snd _ _)

/-- The extension of a natural pairing to the products with a diagram is natural. -/
theorem pairKeep_natural (R : D ⥤ SSet.{u}) {ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d}
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f) (d d' : D)
    (f : d ⟶ d') :
    (F ⊗ R).map f ▷ S ≫ pairKeep R ι d' = pairKeep R ι d ≫ (F' ⊗ R).map f := by
  refine NatTrans.ext (funext fun c => ?_)
  ext x
  exact Prod.ext (congrArg (fun ψ => ψ.app c (x.1.1, x.2)) (hι d d' f)) rfl

/-- The value at a vertex of the restriction of a family along a pairing and a constant map
is the value of the family at the image of the vertex under the pairing. -/
theorem CoherentFamily.evalAt_pair_const {C : D ⥤ SSet.{u}} {K : SSet.{u}}
    (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d) (s : S _⦋0⦌) (d : D) (x : F.obj d _⦋0⦌)
    (φ : CoherentFamily F' C K) :
    (φ.pair ι (SSet.const s)).evalAt d x = φ.evalAt d ((ι d).app (op ⦋0⦌) (x, s)) := by
  have h : lift (SSet.const x) (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) ≫
        pairTwist S Δ[0] (ι d) (SSet.const s) =
      lift (SSet.const ((ι d).app (op ⦋0⦌) (x, s)))
        (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) := by
    refine NatTrans.ext (funext fun c => ?_)
    ext k
    refine Prod.ext ?_ rfl
    exact congrArg (fun f => f (x, s)) ((ι d).naturality (c.unop.const ⦋0⦌ 0).op)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ 0 (ComposableArrows.mk₀ d)) h)

/-- The restriction of a transformation `Z` at a vertex `s`: the family of `Z` restricted
along the pairing and the constant map at `s`. -/
theorem coherentNat.restrict_app_vertex (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f) {C : D ⥤ SSet.{u}}
    (Z : coherentNat F' C _⦋0⦌) (s : S _⦋0⦌) :
    ((coherentNat.restrict ι hι Z).app (op ⦋0⦌) s).1 = Z.1.pair ι (SSet.const s) := by
  have e : ⦋0⦌.const ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  have h1 : (SSet.const (X := S) Z).app (op ⦋0⦌) s = Z := by
    change (coherentNat F' C).map (⦋0⦌.const ⦋0⦌ 0).op Z = Z
    rw [e, op_id, Functor.map_id_apply]
  have h2 : (SSet.yonedaEquiv.symm s : _ ⟶ S) = SSet.const s := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change s = S.map (⦋0⦌.const ⦋0⦌ 0).op s
    rw [e, op_id, Functor.map_id_apply]
  change CoherentFamily.pair ι (SSet.yonedaEquiv.symm s)
    ((SSet.const (X := S) Z).app (op ⦋0⦌) s).1 = _
  rw [h1, h2]

/-- The value at a vertex `x` of the restriction of a transformation `Z` at a vertex `s` is
the value of `Z` at the image of `(x, s)` under the pairing. -/
theorem coherentNat.evalAt_restrict (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f) {C : D ⥤ SSet.{u}}
    (Z : coherentNat F' C _⦋0⦌) (s : S _⦋0⦌) (d : D) (x : F.obj d _⦋0⦌) :
    (coherentNat.evalAt d x).app (op ⦋0⦌) ((coherentNat.restrict ι hι Z).app (op ⦋0⦌) s) =
      (coherentNat.evalAt d ((ι d).app (op ⦋0⦌) (x, s))).app (op ⦋0⦌) Z := by
  change SSet.yonedaEquiv (((coherentNat.restrict ι hι Z).app (op ⦋0⦌) s).1.evalAt d x) =
    SSet.yonedaEquiv (Z.1.evalAt d ((ι d).app (op ⦋0⦌) (x, s)))
  rw [coherentNat.restrict_app_vertex, CoherentFamily.evalAt_pair_const]

/-- At a vertex `s` at which a pairing of a diagram with itself is the identity, the
restriction of a transformation `Z` is `Z`. -/
theorem coherentNat.restrict_app_of_id (ι : ∀ d, F.obj d ⊗ S ⟶ F.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F.map f) {C : D ⥤ SSet.{u}}
    (Z : coherentNat F C _⦋0⦌) (s : S _⦋0⦌)
    (hs : ∀ (d : D) (c : SimplexCategoryᵒᵖ) (x : (F.obj d).obj c),
      (ι d).app c (x, S.map (c.unop.const ⦋0⦌ 0).op s) = x) :
    (coherentNat.restrict ι hι Z).app (op ⦋0⦌) s = Z := by
  refine Subtype.ext ((coherentNat.restrict_app_vertex ι hι Z s).trans ?_)
  funext n σ
  have h : pairTwist S Δ[n] (ι σ.left) (SSet.const (X := Δ[0]) s) = 𝟙 _ := by
    refine NatTrans.ext (funext fun c => ?_)
    ext x
    exact Prod.ext (hs σ.left c x.1) rfl
  exact (congrArg (· ≫ Z.1 n σ) h).trans (Category.id_comp _)

end Maps

section Equivariant

variable (G : SSet.{u}) [GrpObj G]

/-- When a pairing does not change under the action of a simplicial group on both of its
arguments, the inverse acting on the first argument is the group acting on the second. -/
theorem actionTwist_pairTwist {P P' : SSet.{u}} [ModObj G P] (S A : SSet.{u}) [ModObj G S]
    {K : SSet.{u}} (ι : P ⊗ S ⟶ P')
    (hinv : ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c) (x : P.obj c) (s : S.obj c),
      ι.app c (smulApp G P g x, smulApp G S g s) = ι.app c (x, s))
    (γ : K ⟶ G) (β : K ⟶ S) :
    actionTwist G P A γ ≫ pairTwist S A ι β =
      pairTwist S A ι (lift γ β ≫ ModObj.smul (M := G) (X := S)) := by
  refine NatTrans.ext (funext fun c => ?_)
  ext x
  refine Prod.ext ?_ rfl
  change ι.app c (smulApp G P (invApp G (γ.app c x.2.2)) x.1, β.app c x.2.2) =
    ι.app c (x.1, smulApp G S (γ.app c x.2.2) (β.app c x.2.2))
  rw [← hinv c (γ.app c x.2.2) (smulApp G P (invApp G (γ.app c x.2.2)) x.1) (β.app c x.2.2),
    ← mulApp_smulApp, mulApp_invApp, oneApp_smulApp]

variable {D : Type} [SmallCategory D] {F F' C : D ⥤ SSet.{u}} {S : SSet.{u}}
  [∀ d, ModObj G (F.obj d)] [ModObj G S]

/-- The translate of the restriction of a family along an invariant pairing is the
restriction along the translated map to `S`. -/
theorem CoherentFamily.translate_pair {K : SSet.{u}} (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hinv : ∀ (d : D) (c : SimplexCategoryᵒᵖ) (g : G.obj c) (x : (F.obj d).obj c)
      (s : S.obj c), (ι d).app c (smulApp G (F.obj d) g x, smulApp G S g s) = (ι d).app c (x, s))
    (γ : K ⟶ G) (β : K ⟶ S) (φ : CoherentFamily F' C K) :
    (φ.pair ι β).translate G γ = φ.pair ι (lift γ β ≫ ModObj.smul (M := G) (X := S)) := by
  funext n σ
  simp only [CoherentFamily.translate, CoherentFamily.pair]
  rw [← Category.assoc, actionTwist_pairTwist G S Δ[n] (ι σ.left) (hinv σ.left)]

/-- The restriction of a homotopy coherent natural transformation along a pairing that does
not change under the action of a simplicial group on both of its arguments is equivariant:
the simplex `g • s` goes to the translate by `g` of the image of `s`. -/
theorem coherentNat.isModHom_restrict [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F.map f)]
    (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f)
    (hinv : ∀ (d : D) (c : SimplexCategoryᵒᵖ) (g : G.obj c) (x : (F.obj d).obj c)
      (s : S.obj c), (ι d).app c (smulApp G (F.obj d) g x, smulApp G S g s) = (ι d).app c (x, s))
    (Z : coherentNat F' C _⦋0⦌) :
    letI := coherentNat.modObj G F C
    IsModHom G (coherentNat.restrict ι hι Z) := by
  let _ := coherentNat.modObj G F C
  refine (isModHom_iff_smulApp G _ _ _).2 fun c g s => Subtype.ext ?_
  have e : (SSet.yonedaEquiv.symm (smulApp G S g s) : _ ⟶ S) =
      lift (SSet.yonedaEquiv.symm g) (SSet.yonedaEquiv.symm s) ≫
        ModObj.smul (M := G) (X := S) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    refine congrArg (fun q => (ModObj.smul (M := G) (X := S)).app c q) (Prod.ext ?_ ?_)
    · exact (SSet.yonedaEquiv.apply_symm_apply g).symm.trans
        ((congrArg SSet.yonedaEquiv (lift_fst _ _).symm).trans (SSet.yonedaEquiv_comp _ _))
    · exact (SSet.yonedaEquiv.apply_symm_apply s).symm.trans
        ((congrArg SSet.yonedaEquiv (lift_snd _ _).symm).trans (SSet.yonedaEquiv_comp _ _))
  change CoherentFamily.pair ι (SSet.yonedaEquiv.symm (smulApp G S g s)) _ =
    (CoherentFamily.pair ι (SSet.yonedaEquiv.symm s) _).translate G (SSet.yonedaEquiv.symm g)
  rw [CoherentFamily.translate_pair G ι hinv, e]
  rfl

end Equivariant

section MonoidalFun

variable {n : ℕ} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {S : SSet.{u}}

/-- A pairing of two functors from Segal's category `Γ` to n-uple simplicial spaces that
commutes with the structure maps of the n-uple simplicial spaces and with the maps induced by
the morphisms of `Γ` is a natural pairing of the diagrams `(⟨m⟩, l) ↦ A⟨m⟩_l`. -/
theorem symmMonoidalFun.pairing_natural
    {j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj K ⊗ S ⟶ (A'.obj m).obj K}
    (hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (A.obj m).map g ▷ S ≫ j m K' = j m K ≫ (A'.obj m).map g)
    (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app K ▷ S ≫ j m' K = j m K ≫ (A'.map f).app K)
    (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d') :
    (Functor.uncurry.obj A).map f ▷ S ≫ j d'.1 d'.2 =
      j d.1 d.2 ≫ (Functor.uncurry.obj A').map f := by
  refine NatTrans.ext (funext fun c => ?_)
  ext x
  have h1 := congrArg (fun ψ => ψ.app c x) (happ d.1 d'.1 f.1 d.2)
  have h2 := congrArg (fun ψ => ψ.app c (((A.map f.1).app d.2).app c x.1, x.2))
    (hmap d'.1 d.2 d'.2 f.2)
  exact h2.trans (congrArg (((A'.obj d'.1).map f.2).app c) h1)

/-- The restriction of a symmetric monoidal functor `Z` out of `A'` along a pairing
`A⟨m⟩_K × S ⟶ A'⟨m⟩_K` compatible with all structure maps: the map of simplicial sets from
`S` to the space of symmetric monoidal functors out of `A` that sends a vertex `s` of `S` to
the functor `x ↦ Z (j (x, s))`. -/
def symmMonoidalFun.restrict
    (j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj K ⊗ S ⟶ (A'.obj m).obj K)
    (hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (A.obj m).map g ▷ S ≫ j m K' = j m K ≫ (A'.obj m).map g)
    (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app K ▷ S ≫ j m' K = j m K ≫ (A'.map f).app K)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (Z : (symmMonoidalFun A' B).Obj) :
    S ⟶ (symmMonoidalFun A B).core :=
  coherentNat.restrict (pairKeep (F := Functor.uncurry.obj A) (F' := Functor.uncurry.obj A')
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)) fun d => j d.1 d.2)
    (pairKeep_natural _ (symmMonoidalFun.pairing_natural hmap happ)) Z

/-- The value at a cell `x` of `A⟨1⟩` of the restriction of a symmetric monoidal functor `Z`
at a vertex `s` is the value of `Z` at the image of `(x, s)` under the pairing. -/
theorem symmMonoidalFun.evalAt_restrict
    (j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj K ⊗ S ⟶ (A'.obj m).obj K)
    (hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (A.obj m).map g ▷ S ≫ j m K' = j m K ≫ (A'.obj m).map g)
    (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app K ▷ S ≫ j m' K = j m K ≫ (A'.map f).app K)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (Z : (symmMonoidalFun A' B).Obj)
    (s : S _⦋0⦌) (K : (Fin n → SimplexCategory)ᵒᵖ) (x : ((A.obj (1 : ℕ)).obj K) _⦋0⦌) :
    (symmMonoidalFun.evalAt B K x).app (op ⦋0⦌)
        ((symmMonoidalFun.restrict j hmap happ Z).app (op ⦋0⦌) s) =
      (symmMonoidalFun.evalAt B K ((j (1 : ℕ) K).app (op ⦋0⦌) (x, s))).app (op ⦋0⦌) Z :=
  coherentNat.evalAt_restrict (pairKeep (F := Functor.uncurry.obj A) (F' := Functor.uncurry.obj A')
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)) fun d => j d.1 d.2)
    (pairKeep_natural _ (symmMonoidalFun.pairing_natural hmap happ)) Z s
    (((1 : ℕ), K) : SegalGamma × _) ⟨x, ULift.up (Quot.mk _ (toZero K.unop))⟩

/-- At a vertex `s` at which a pairing of `A` with itself is the identity, the restriction
of a symmetric monoidal functor `Z` is `Z`. -/
theorem symmMonoidalFun.restrict_app_of_id
    (j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj K ⊗ S ⟶ (A.obj m).obj K)
    (hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (A.obj m).map g ▷ S ≫ j m K' = j m K ≫ (A.obj m).map g)
    (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app K ▷ S ≫ j m' K = j m K ≫ (A.map f).app K)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (Z : (symmMonoidalFun A B).Obj)
    (s : S _⦋0⦌)
    (hs : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
      (x : ((A.obj m).obj K).obj c), (j m K).app c (x, S.map (c.unop.const ⦋0⦌ 0).op s) = x) :
    (symmMonoidalFun.restrict j hmap happ Z).app (op ⦋0⦌) s = Z :=
  coherentNat.restrict_app_of_id
    (pairKeep (F := Functor.uncurry.obj A) (F' := Functor.uncurry.obj A)
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)) fun d => j d.1 d.2)
    (pairKeep_natural _ (symmMonoidalFun.pairing_natural hmap happ)) Z s
    (fun d c x => Prod.ext (hs d.1 d.2 c x.1) rfl)

/-- The restriction of a symmetric monoidal functor along a pairing that does not change
when a simplicial group acts on both of its arguments is equivariant for the action of the
group on the symmetric monoidal functors out of `A`. -/
theorem symmMonoidalFun.isModHom_restrict (G : SSet.{u}) [GrpObj G]
    [∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ), ModObj G ((A.obj m).obj k)]
    [∀ (m : SegalGamma) (k k' : (Fin n → SimplexCategory)ᵒᵖ) (g : k ⟶ k'),
      IsModHom G ((A.obj m).map g)]
    [∀ (m m' : SegalGamma) (f : m ⟶ m') (k : (Fin n → SimplexCategory)ᵒᵖ),
      IsModHom G ((A.map f).app k)]
    [ModObj G S]
    (j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj K ⊗ S ⟶ (A'.obj m).obj K)
    (hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (A.obj m).map g ▷ S ≫ j m K' = j m K ≫ (A'.obj m).map g)
    (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app K ▷ S ≫ j m' K = j m K ≫ (A'.map f).app K)
    (hinv : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
      (g : G.obj c) (x : ((A.obj m).obj K).obj c) (s : S.obj c),
      (j m K).app c (smulApp G _ g x, smulApp G S g s) = (j m K).app c (x, s))
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (Z : (symmMonoidalFun A' B).Obj) :
    IsModHom G (symmMonoidalFun.restrict j hmap happ Z) := by
  let _ : ∀ d, ModObj G ((Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))).obj d) :=
    fun d => tensorLeftModObj G ((A.obj d.1).obj d.2) _
  have _ : ∀ (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d'),
      IsModHom G ((Functor.uncurry.obj A ⊗
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))).map f) :=
    fun d d' f => isModHom_tensorHom G _ ((A.map f.1).app d.2 ≫ (A.obj d'.1).map f.2) _
  exact coherentNat.isModHom_restrict G
    (pairKeep (F := Functor.uncurry.obj A) (F' := Functor.uncurry.obj A')
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)) fun d => j d.1 d.2)
    (pairKeep_natural _ (symmMonoidalFun.pairing_natural hmap happ))
    (fun d c g x s => Prod.ext (hinv d.1 d.2 c g x.1 s) rfl) Z

end MonoidalFun

end HigherCat
