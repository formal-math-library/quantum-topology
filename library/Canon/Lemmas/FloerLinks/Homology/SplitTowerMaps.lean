/-
Images and renumberings of split towers, and the components of a step.
-/
import Canon.Lemmas.FloerLinks.Homology.SplitTower

/-!
# Images of split towers and the components of a step

An exact functor takes a split tower to one whose components are the images of the old ones, if it
respects connecting maps.  In a step along a short exact sequence of functors the components
within the quotient and within the subfunctor are images, one component links each piece under
the quotient to the same piece under the subfunctor by the connecting map of the sequence there,
and all others vanish.

## Main definitions

* `FloerLinks.SplitTower.map`, `FloerLinks.SplitTower.reindex`
* `FloerLinks.SplitTower.mappedComponent`

## Main results

* `FloerLinks.SplitTower.map_component`
* `FloerLinks.SplitTower.component_step_inl_inl`, `component_step_inr_inr`,
  `component_step_inr_inl`, `component_step_inl_inr`, `component_step_inl_inr_ne`
-/

universe w₁ w₂ v v' u u'

open CategoryTheory Category Limits DerivedCategory

noncomputable section

namespace FloerLinks.SplitTower

variable {C : Type u} [Category.{v} C] [Abelian C] {C' : Type u'} [Category.{v'} C'] [Abelian C']
  {ι : Type} [Fintype ι] {ht : ι → ℤ} {B : CochainComplex C ℤ}

/-- The image of a tower under an exact functor. -/
def map (T : SplitTower ι ht B) (G : CochainComplex C ℤ ⥤ CochainComplex C' ℤ) [G.Additive]
    (hG : ∀ S : ShortComplex (CochainComplex C ℤ), S.ShortExact → (S.map G).ShortExact) :
    SplitTower ι ht (G.obj B) where
  F r := G.obj (T.F r)
  gr r := G.obj (T.gr r)
  incl r r' h := G.map (T.incl r r' h)
  proj r := G.map (T.proj r)
  incl_proj r r' h := by rw [← G.map_comp, T.incl_proj, G.map_zero]
  shortExact r r' h := hG _ (T.shortExact r r' h)
  top := by
    obtain ⟨c, hc⟩ := T.top
    exact ⟨c, fun r hr => G.map_isZero (hc r hr)⟩
  neg r hr := G.map_isZero (T.neg r hr)
  base := G.mapIso T.base
  piece x := G.obj (T.piece x)
  inj x r := G.map (T.inj x r)
  prj x r := G.map (T.prj x r)
  inj_eq_zero x r h := by rw [T.inj_eq_zero x r h, G.map_zero]
  prj_eq_zero x r h := by rw [T.prj_eq_zero x r h, G.map_zero]
  inj_prj x r h := by rw [← G.map_comp, T.inj_prj x r h, G.map_id]
  inj_prj_ne x y r h := by rw [← G.map_comp, T.inj_prj_ne x y r h, G.map_zero]
  total r := by simp only [← G.map_comp, ← G.map_sum, T.total, G.map_id]

/-- The same tower over a renumbered set of pieces and an isomorphic complex. -/
def reindex {κ : Type} [Fintype κ] {hk : κ → ℤ} (T : SplitTower ι ht B) (e : κ ≃ ι)
    (he : ∀ x, hk x = ht (e x)) {B' : CochainComplex C ℤ} (i : B' ≅ B) :
    SplitTower κ hk B' where
  F := T.F
  gr := T.gr
  incl := T.incl
  proj := T.proj
  incl_proj := T.incl_proj
  shortExact := T.shortExact
  top := T.top
  neg := T.neg
  base := i ≪≫ T.base
  piece x := T.piece (e x)
  inj x := T.inj (e x)
  prj x := T.prj (e x)
  inj_eq_zero x r h := T.inj_eq_zero _ r (he x ▸ h)
  prj_eq_zero x r h := T.prj_eq_zero _ r (he x ▸ h)
  inj_prj x r h := T.inj_prj _ r (he x ▸ h)
  inj_prj_ne x y r h := T.inj_prj_ne _ _ r fun hxy => h (e.injective hxy)
  total r := by rw [← T.total r, ← e.sum_comp fun x => T.prj x r ≫ T.inj x r]

section Derived

variable [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} C'] (T : SplitTower ι ht B)

/-- A component can be read at any name of the height. -/
theorem component_eq (x y : ι) (r r' : ℤ) (h : r + 1 = r') (hx : ht x = r) :
    T.component x y = Q.map (T.inj x r) ≫ T.connecting r r' h ≫
      (Q.map (T.prj y r'))⟦(1 : ℤ)⟧' := by
  subst h hx
  rfl

/-- The components of a renumbered tower. -/
theorem component_reindex {κ : Type} [Fintype κ] {hk : κ → ℤ} (e : κ ≃ ι)
    (he : ∀ x, hk x = ht (e x)) {B' : CochainComplex C ℤ} (i : B' ≅ B) (x y : κ) :
    (T.reindex e he i).component x y = T.component (e x) (e y) :=
  (T.component_eq (e x) (e y) (hk x) (hk x + 1) rfl (he x).symm).symm

variable (G : CochainComplex C ℤ ⥤ CochainComplex C' ℤ) [G.Additive]
  (hG : ∀ S : ShortComplex (CochainComplex C ℤ), S.ShortExact → (S.map G).ShortExact)

/-- The image of a component under a functor of complexes. -/
def mappedComponent (x y : ι) : Q.obj (G.obj (T.piece x)) ⟶ (Q.obj (G.obj (T.piece y)))⟦(1 : ℤ)⟧ :=
  (T.map G hG).component x y

/-- **A functor that respects connecting maps carries components to components.** -/
theorem map_component {F : DerivedCategory C ⥤ DerivedCategory C'} [F.CommShift ℤ]
    [G.CommShift ℤ] (hc : CochainComplex.MapsConnectingMaps G) (β : Q ⋙ F ⟶ G ⋙ Q)
    [NatTrans.CommShift β ℤ] (x y : ι) :
    β.app (T.piece x) ≫ T.mappedComponent G hG x y =
      F.map (T.component x y) ≫ (F.commShiftIso (1 : ℤ)).hom.app _ ≫
        (β.app (T.piece y))⟦(1 : ℤ)⟧' := by
  have hd := DerivedCategory.map_triangleOfSESδ (F := F) hc β
    (T.shortExact (ht x) (ht x + 1) rfl) (hG _ (T.shortExact (ht x) (ht x + 1) rfl))
  have hn (A A' : CochainComplex C ℤ) (g : A ⟶ A') :
      F.map (Q.map g) ≫ β.app A' = β.app A ≫ Q.map (G.map g) := β.naturality g
  have hs : ∀ {A A' : CochainComplex C ℤ} (g : A ⟶ A'),
      F.map ((Q.map g)⟦(1 : ℤ)⟧' ) ≫ (F.commShiftIso (1 : ℤ)).hom.app _ ≫ (β.app A')⟦(1 : ℤ)⟧' =
        (F.commShiftIso (1 : ℤ)).hom.app _ ≫ (β.app A)⟦(1 : ℤ)⟧' ≫
          (Q.map (G.map g))⟦(1 : ℤ)⟧' := fun g => by
    rw [← Functor.map_comp, ← hn, Functor.map_comp]
    exact ((F.commShiftIso (1 : ℤ)).hom.naturality_assoc (Q.map g) _)
  simp only [component, connecting, mappedComponent, map, F.map_comp, assoc]
  rw [hs (T.prj y (ht x + 1)), reassoc_of% hs (T.proj (ht x + 1))]
  rw [reassoc_of% hd, ← reassoc_of% hn _ _ (T.inj x (ht x))]
  exact congrArg (F.map _ ≫ ·) (assoc _ _ _).symm

end Derived

section Step

variable [HasDerivedCategory.{w₂} C'] (T : SplitTower ι ht B) (Φ : FunctorStep C C')

/-- Splitting the outer maps of a component of a step off its middle. -/
theorem map_comp_sandwich {A A' M M' N N' : CochainComplex C' ℤ} (a : A ⟶ A') (b : A' ⟶ M)
    {δ : Q.obj M ⟶ (Q.obj M')⟦(1 : ℤ)⟧} {c : M' ⟶ N'} (d : N' ⟶ N) {L : CochainComplex C' ℤ}
    {b' : M ⟶ L} {e : A' ⟶ L} (he : b ≫ b' = e) {k : Q.obj L ⟶ (Q.obj N')⟦(1 : ℤ)⟧}
    (h : δ ≫ (Q.map c)⟦(1 : ℤ)⟧' = Q.map b' ≫ k) :
    Q.map (a ≫ b) ≫ δ ≫ (Q.map (c ≫ d))⟦(1 : ℤ)⟧' =
      Q.map (a ≫ e) ≫ k ≫ (Q.map d)⟦(1 : ℤ)⟧' := by
  subst he
  simp only [Q.map_comp, Functor.map_comp, assoc, reassoc_of% h]

/-- Splitting the outer maps of a component of a step off a middle that is known. -/
theorem map_comp_sandwich' {A A' M M' N N' N'' : CochainComplex C' ℤ} (a : A ⟶ A') (b : A' ⟶ M)
    {δ : Q.obj M ⟶ (Q.obj M')⟦(1 : ℤ)⟧} {c : M' ⟶ N'} {f : N' ⟶ N} {c' : N' ⟶ N''}
    {d : N'' ⟶ N} (hf : f = c' ≫ d) {k : Q.obj A' ⟶ (Q.obj N'')⟦(1 : ℤ)⟧}
    (h : Q.map b ≫ δ ≫ (Q.map (c ≫ c'))⟦(1 : ℤ)⟧' = k) :
    Q.map (a ≫ b) ≫ δ ≫ (Q.map (c ≫ f))⟦(1 : ℤ)⟧' =
      Q.map a ≫ k ≫ (Q.map d)⟦(1 : ℤ)⟧' := by
  subst hf h
  simp only [Q.map_comp, Functor.map_comp, assoc]

/-- **Within the quotient the components are images.** -/
theorem component_step_inl_inl (x y : ι) :
    (T.step Φ).component (.inl x) (.inl y) = T.mappedComponent Φ.G₀ Φ.exact₀ x y := by
  have h := T.connecting_step_snd Φ (ht x) (ht x + 1) rfl
  show Q.map (Φ.G₀.map (T.inj x (ht x)) ≫ biprod.inr) ≫ (T.step Φ).connecting (ht x) (ht x + 1) rfl ≫
      (Q.map ((biprod.snd : T.stepGr Φ (ht x + 1) ⟶ _) ≫
        Φ.G₀.map (T.prj y (ht x + 1))))⟦(1 : ℤ)⟧' = _
  refine (map_comp_sandwich _ _ _ biprod.inr_snd h).trans ?_
  rw [comp_id]
  simp only [mappedComponent, component, connecting, map]
  rfl

/-- **The components out of the subfunctor into the quotient vanish.** -/
theorem component_step_inr_inl (x y : ι) : (T.step Φ).component (.inr x) (.inl y) = 0 := by
  have h := T.connecting_step_snd Φ (ht x + 1) (ht x + 1 + 1) rfl
  show Q.map (Φ.G₁.map (T.inj x (ht x + 1 - 1)) ≫ biprod.inl) ≫
      (T.step Φ).connecting (ht x + 1) (ht x + 1 + 1) rfl ≫
        (Q.map ((biprod.snd : T.stepGr Φ (ht x + 1 + 1) ⟶ _) ≫
          Φ.G₀.map (T.prj y (ht x + 1 + 1))))⟦(1 : ℤ)⟧' = 0
  refine (map_comp_sandwich _ _ _ biprod.inl_snd h).trans ?_
  rw [comp_zero, Q.map_zero, zero_comp]

/-- **Within the subfunctor the components are images.** -/
theorem component_step_inr_inr (x y : ι) :
    (T.step Φ).component (.inr x) (.inr y) = T.mappedComponent Φ.G₁ Φ.exact₁ x y := by
  have h := T.inl_connecting_step Φ (ht x + 1) (ht x + 1 + 1) rfl
  show Q.map (Φ.G₁.map (T.inj x (ht x + 1 - 1)) ≫ biprod.inl) ≫
      (T.step Φ).connecting (ht x + 1) (ht x + 1 + 1) rfl ≫
        (Q.map ((biprod.fst : T.stepGr Φ (ht x + 1 + 1) ⟶ _) ≫
          Φ.G₁.map (T.prj y (ht x + 1 + 1 - 1))))⟦(1 : ℤ)⟧' = _
  rw [Q.map_comp, assoc]
  refine (congrArg (_ ≫ ·) ((assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h).trans (assoc _ _ _)))).trans ?_
  have e : (Q.map (biprod.inl : _ ⟶ T.stepGr Φ (ht x + 1 + 1)))⟦(1 : ℤ)⟧' ≫
      (Q.map ((biprod.fst : T.stepGr Φ (ht x + 1 + 1) ⟶ _) ≫
        Φ.G₁.map (T.prj y (ht x + 1 + 1 - 1))))⟦(1 : ℤ)⟧' =
      (Q.map (Φ.G₁.map (T.prj y (ht x + 1 + 1 - 1))))⟦(1 : ℤ)⟧' := by
    rw [← Functor.map_comp, ← Q.map_comp, biprod.inl_fst_assoc]
  refine (congrArg (Q.map _ ≫ ·) (congrArg (_ ≫ ·)
    ((assoc _ _ _).trans (congrArg (_ ≫ ·) e)))).trans ?_
  exact (((T.map Φ.G₁ Φ.exact₁).component_eq x y (ht x + 1 - 1) (ht x + 1 + 1 - 1)
    (by omega) (by omega)).trans (congrArg (Q.map _ ≫ ·) (assoc _ _ _))).symm

/-- The component from the quotient to the subfunctor one higher, before the pieces are read. -/
theorem component_step_inl_inr_eq (x y : ι) :
    (T.step Φ).component (.inl x) (.inr y) =
      triangleOfSESδ (Φ.shortExact (T.piece x)) ≫
        (Q.map (Φ.G₁.map (T.inj x (ht x) ≫ T.prj y (ht x))))⟦(1 : ℤ)⟧' := by
  have hr : ht x + 1 - 1 = ht x := by omega
  have h := T.inr_connecting_step_fst Φ (ht x) (ht x + 1) rfl hr
  have hn := triangleOfSESδ_naturality (Φ.shortExact (T.piece x)) (Φ.shortExact (T.gr (ht x)))
    (Φ.seqMap (T.inj x (ht x)))
  have hp : T.prj y (ht x + 1 - 1) = eqToHom (congrArg T.gr hr) ≫ T.prj y (ht x) := by
    have : ∀ s, ∀ hs : s = ht x, T.prj y s = eqToHom (congrArg T.gr hs) ≫ T.prj y (ht x) := by
      rintro _ rfl
      simp
    exact this _ hr
  show Q.map (Φ.G₀.map (T.inj x (ht x)) ≫ biprod.inr) ≫
      (T.step Φ).connecting (ht x) (ht x + 1) rfl ≫
        (Q.map ((biprod.fst : T.stepGr Φ (ht x + 1) ⟶ _) ≫
          Φ.G₁.map (T.prj y (ht x + 1 - 1))))⟦(1 : ℤ)⟧' = _
  rw [hp]
  refine (map_comp_sandwich' _ _ (Φ.G₁.map_comp _ _) h).trans ?_
  rw [Φ.G₁.map_comp, Q.map_comp, Functor.map_comp]
  exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn.symm).trans (assoc _ _ _))

/-- **The component of a piece to itself one higher is the connecting map of the functors.** -/
theorem component_step_inl_inr (x : ι) :
    (T.step Φ).component (.inl x) (.inr x) = triangleOfSESδ (Φ.shortExact (T.piece x)) := by
  rw [component_step_inl_inr_eq, T.inj_prj x _ rfl, Φ.G₁.map_id, Q.map_id, CategoryTheory.Functor.map_id]
  exact comp_id _

/-- **Other components from the quotient into the subfunctor vanish.** -/
theorem component_step_inl_inr_ne {x y : ι} (h : x ≠ y) :
    (T.step Φ).component (.inl x) (.inr y) = 0 := by
  rw [component_step_inl_inr_eq, T.inj_prj_ne x y _ h, Φ.G₁.map_zero, Q.map_zero, Functor.map_zero,
    comp_zero]
  rfl

end Step

end FloerLinks.SplitTower

end
