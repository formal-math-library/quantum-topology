import Canon.Lemmas.LanglandsSatake.Fibre.PairingClasses

/-!
# The comparisons behind the products of classes of pairings

In a system of inverse images with external products a comparison `ι₀ : s^* O → O ⊠ O` at the base
space `pt` gives comparisons `r^* O → p^* O ⊠ q^* O` on every product, by pulling it back along
`p × q`. These are compatible with inverse images along products of maps, and with the
associativity of external products as soon as `ι₀` is on the threefold product of `pt`. The
equation of associated pairings written with the comparisons of external products with one inverse
image is the one that makes moving classes associative.

## Main definitions

* `LanglandsSatake.ExternalSystem.pointUnit`: the comparison on a product.

## Main results

* `LanglandsSatake.ExternalSystem.pointUnit_pullback`
* `LanglandsSatake.AssociatorSystem.pointUnit_assoc`
* `LanglandsSatake.ExternalSystem.gradedPre_theta_extClasses_idMap_right`, `_left`
* `LanglandsSatake.AssociatorSystem.hassoc_of_components`
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M}

section Slides

variable {C D : Type*} [Category C] [Category D]

/-- Composites regrouped around an image of a composite. -/
theorem slide_right {F : C ⥤ D} {X : D} {A B : C} {Y A' Z : D} {y : A ⟶ B} {t : F.obj B ⟶ Y}
    {t₀ : F.obj A ⟶ A'} {y' : A' ⟶ Y} (h : F.map y ≫ t = t₀ ≫ y') {A₀ : C} (u : X ⟶ F.obj A₀)
    (x : A₀ ⟶ A) (v : Y ⟶ Z) : u ≫ F.map (x ≫ y) ≫ t ≫ v = (u ≫ F.map x ≫ t₀) ≫ (y' ≫ v) := by
  simp [reassoc_of% h]

/-- Composites regrouped around an image of three maps. -/
theorem slide_three {F : C ⥤ D} {X : D} {A₀ A₁ A₂ A₃ : C} {Z : D} (u : X ⟶ F.obj A₀)
    (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (c : A₂ ⟶ A₃) (t : F.obj A₃ ⟶ Z) :
    u ≫ F.map (a ≫ b ≫ c) ≫ t = (u ≫ F.map a ≫ F.map b) ≫ (F.map c ≫ t) := by
  simp

/-- Composites regrouped before an equal composite. -/
theorem slide_left {X A B Y Z W : D} {c : B ⟶ Y} {t : Y ⟶ Z} {r : B ⟶ W} {r' : W ⟶ Z}
    (h : c ≫ t = r ≫ r') (u : X ⟶ A) (x : A ⟶ B) :
    (u ≫ x ≫ c) ≫ t = (u ≫ x) ≫ (r ≫ r') := by
  simp [h]

/-- Composites regrouped along a natural map and an associativity. -/
theorem slide_assoc {F : C ⥤ D} {X A B : D} {A₁ A₂ A₃ A₄ : C} {Z : D} {x : A ⟶ B}
    {c : B ⟶ F.obj A₃} {c₁ : A ⟶ F.obj A₂} {x' : A₂ ⟶ A₃} (h : x ≫ c = c₁ ≫ F.map x')
    {u : X ⟶ A} {u' : X ⟶ F.obj A₁} {a : A₁ ⟶ A₂} (h' : u ≫ c₁ = u' ≫ F.map a) (p : A₃ ⟶ A₄)
    (m : F.obj A₄ ⟶ Z) : (u ≫ x) ≫ (c ≫ F.map p ≫ m) = u' ≫ F.map (a ≫ x' ≫ p) ≫ m := by
  simp [reassoc_of% h, reassoc_of% h']

/-- Composites regrouped at a natural map at the end. -/
theorem slide_last {F : C ⥤ D} {X : D} {A₁ A₂ A₃ : C} {Z W : D} {y : A₂ ⟶ A₃} {m : F.obj A₃ ⟶ Z}
    {m₀ : F.obj A₂ ⟶ W} {z : W ⟶ Z} (h : F.map y ≫ m = m₀ ≫ z) (u : X ⟶ F.obj A₁)
    (x : A₁ ⟶ A₂) : u ≫ F.map (x ≫ y) ≫ m = (u ≫ F.map x ≫ m₀) ≫ z := by
  simp [h]

end Slides

namespace ExternalSystem

open PullbackSystem

variable (E : ExternalSystem Φ)

/-- External products of maps compose. -/
theorem emap_emap {P Q : V} {A A' A'' : M P} {B B' B'' : M Q} (a : A ⟶ A') (b : B ⟶ B')
    (a' : A' ⟶ A'') (b' : B' ⟶ B'') : E.emap a b ≫ E.emap a' b' = E.emap (a ≫ a') (b ≫ b') := by
  simp [emap, NatTrans.naturality_assoc]

/-- The external product of identities. -/
theorem emap_id_id {P Q : V} (A : M P) (B : M Q) : E.emap (𝟙 A) (𝟙 B) = 𝟙 _ := by
  simp [emap]

/-- The comparison is natural in the two modules together. -/
theorem theta_emap {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) {A A' : M U} (a : A ⟶ A') {B B' : M W}
    (b : B ⟶ B') : (Φ.pull (E.tmap f g)).map (E.emap a b) ≫ E.theta f g A' B' =
      E.theta f g A B ≫ E.emap ((Φ.pull f).map a) ((Φ.pull g).map b) := by
  rw [emap, Functor.map_comp, Category.assoc, E.theta_naturality_right,
    ← Category.assoc, E.theta_naturality_left, Category.assoc]

variable {pt : V} {O : M pt} {s : (E.tensor.obj pt).obj pt ⟶ pt}
  (ι₀ : (Φ.pull s).obj O ⟶ ((E.ext pt pt).obj O).obj O)

/-- **The comparison `r^* O → p^* O ⊠ q^* O`**: the inverse image of `ι₀` along `p × q`. -/
def pointUnit {P Q : V} (p : P ⟶ pt) (q : Q ⟶ pt) {r : (E.tensor.obj P).obj Q ⟶ pt}
    (h : E.tmap p q ≫ s = r) :
    (Φ.pull r).obj O ⟶ ((E.ext P Q).obj ((Φ.pull p).obj O)).obj ((Φ.pull q).obj O) :=
  (Φ.compMap (E.tmap p q) s r h).app O ≫ (Φ.pull (E.tmap p q)).map ι₀ ≫ E.theta p q O O

/-- **The comparisons commute with inverse images along products of maps**: the hypothesis of
`ExternalSystem.actClasses_pointBox`. -/
theorem pointUnit_pullback {P U Q W : V} {f : P ⟶ U} {g : Q ⟶ W} {pU : U ⟶ pt} {pW : W ⟶ pt}
    {pUW : (E.tensor.obj U).obj W ⟶ pt} {pP : P ⟶ pt} {pQ : Q ⟶ pt}
    {pPQ : (E.tensor.obj P).obj Q ⟶ pt} (hf : f ≫ pU = pP) (hg : g ≫ pW = pQ)
    (hfg : E.tmap f g ≫ pUW = pPQ) (hUW : E.tmap pU pW ≫ s = pUW)
    (hPQ : E.tmap pP pQ ≫ s = pPQ) :
    (Φ.compMap (E.tmap f g) pUW pPQ hfg).app O ≫
        (Φ.pull (E.tmap f g)).map (E.pointUnit ι₀ pU pW hUW) ≫ E.theta f g _ _ =
      E.pointUnit ι₀ pP pQ hPQ ≫
        E.emap ((Φ.compMap f pU pP hf).app O) ((Φ.compMap g pW pQ hg).app O) := by
  subst hf hg
  simp only [pointUnit, Functor.map_comp, Category.assoc]
  erw [← reassoc_of% Φ.compMap_assoc (E.tmap f g) (E.tmap pU pW) s (E.tmap_comp f pU g pW) hUW hPQ
    hfg O]
  erw [← (Φ.compMap (E.tmap f g) (E.tmap pU pW) _ (E.tmap_comp f pU g pW)).naturality_assoc ι₀,
    ← E.theta_comp f pU g pW O O (E.tmap_comp f pU g pW)]

variable [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]

/-- A product with the class of an identity on the right is the image by the external product with
that module, after the comparison with one inverse image. -/
theorem gradedPre_theta_extClasses_idMap_right {P U R : V} (f : P ⟶ U) {A : M U} {A' : M P}
    (C : M R) (x : ∀ i, Ext.{w} ((Φ.pull f).obj A) A' i) :
    gradedPre (E.theta f (𝟙 R) A C) (E.extClasses x (gradedOf ((Φ.idMap R).app C))) =
      gradedPre (E.theta f (𝟙 R) A C ≫ E.emap (𝟙 _) ((Φ.idMap R).app C))
        (gradedMap ((E.ext P R).flip.obj C) x) := by
  rw [extClasses, gradedMap_gradedOf, gradedComp_gradedOf]
  refine (congrArg (gradedPre _)
    (gradedMap_naturality ((E.ext P R).flip.map ((Φ.idMap R).app C)) x)).trans ?_
  rw [gradedPre_gradedPre]
  simp [emap]

omit [∀ P, EnoughInjectives (M P)] in
/-- The same on the left. -/
theorem gradedPre_theta_extClasses_idMap_left {P Q W : V} (g : Q ⟶ W) (A : M P) {B : M W}
    {B' : M Q} (x : ∀ i, Ext.{w} ((Φ.pull g).obj B) B' i) :
    gradedPre (E.theta (𝟙 P) g A B) (E.extClasses (gradedOf ((Φ.idMap P).app A)) x) =
      gradedPre (E.theta (𝟙 P) g A B ≫ E.emap ((Φ.idMap P).app A) (𝟙 _))
        (gradedMap ((E.ext P Q).obj A) x) := by
  rw [extClasses, gradedMap_gradedOf, gradedOf_gradedComp, gradedPre_gradedPre]
  simp [emap]

end ExternalSystem

namespace AssociatorSystem

open PullbackSystem ExternalSystem

variable {E : ExternalSystem Φ} (N : AssociatorSystem E) {pt : V} {O : M pt}
  {s : (E.tensor.obj pt).obj pt ⟶ pt} (ι₀ : (Φ.pull s).obj O ⟶ ((E.ext pt pt).obj O).obj O)

/-- **The comparisons commute with the associativity** on every threefold product if they do on
that of `pt`: the hypothesis of `AssociatorSystem.actClasses_assocM_pointBox`. -/
theorem pointUnit_assoc {P Q R : V} (f : P ⟶ pt) (g : Q ⟶ pt) (h : R ⟶ pt)
    {pPQ : (E.tensor.obj P).obj Q ⟶ pt} {pQR : (E.tensor.obj Q).obj R ⟶ pt}
    {pl : (E.tensor.obj ((E.tensor.obj P).obj Q)).obj R ⟶ pt}
    {pr : (E.tensor.obj P).obj ((E.tensor.obj Q).obj R) ⟶ pt}
    (hPQ : E.tmap f g ≫ s = pPQ) (hQR : E.tmap g h ≫ s = pQR) (hl : E.tmap pPQ h ≫ s = pl)
    (hr : E.tmap f pQR ≫ s = pr) (e : N.assocV P Q R ≫ pr = pl)
    {l₀ : (E.tensor.obj ((E.tensor.obj pt).obj pt)).obj pt ⟶ pt}
    {r₀ : (E.tensor.obj pt).obj ((E.tensor.obj pt).obj pt) ⟶ pt}
    (hl₀ : E.tmap s (𝟙 pt) ≫ s = l₀) (hr₀ : E.tmap (𝟙 pt) s ≫ s = r₀)
    (e₀ : N.assocV pt pt pt ≫ r₀ = l₀) (hs : E.tmap (𝟙 pt) (𝟙 pt) ≫ s = s)
    (h₀ : (Φ.compMap (N.assocV pt pt pt) r₀ l₀ e₀).app O ≫
        (Φ.pull (N.assocV pt pt pt)).map (E.pointUnit ι₀ (𝟙 pt) s hr₀ ≫
          E.emap (𝟙 _) (E.pointUnit ι₀ (𝟙 pt) (𝟙 pt) hs)) ≫ N.assocM _ _ _ =
      E.pointUnit ι₀ s (𝟙 pt) hl₀ ≫ E.emap (E.pointUnit ι₀ (𝟙 pt) (𝟙 pt) hs) (𝟙 _)) :
    (Φ.compMap (N.assocV P Q R) pr pl e).app O ≫
        (Φ.pull (N.assocV P Q R)).map (E.pointUnit ι₀ f pQR hr ≫
          E.emap (𝟙 _) (E.pointUnit ι₀ g h hQR)) ≫ N.assocM _ _ _ =
      E.pointUnit ι₀ pPQ h hl ≫ E.emap (E.pointUnit ι₀ f g hPQ) (𝟙 _) := by
  have hf : f ≫ 𝟙 pt = f := Category.comp_id f
  have hg : g ≫ 𝟙 pt = g := Category.comp_id g
  have hh : h ≫ 𝟙 pt = h := Category.comp_id h
  let cf := (Φ.compMap f (𝟙 pt) f hf).app O
  let cg := (Φ.compMap g (𝟙 pt) g hg).app O
  let ch := (Φ.compMap h (𝟙 pt) h hh).app O
  have hmono : Mono (E.emap (E.emap cf cg) ch) := by
    have : IsSplitMono (E.emap (E.emap cf cg) ch) := IsSplitMono.mk' ⟨E.emap
      (E.emap ((Φ.pull f).map ((Φ.idMap pt).app O)) ((Φ.pull g).map ((Φ.idMap pt).app O)))
      ((Φ.pull h).map ((Φ.idMap pt).app O)), by
        simp only [E.emap_emap, cf, cg, ch, Φ.idMap_right _ (Category.comp_id _) O, eqToHom_refl,
          E.emap_id_id]⟩
    infer_instance
  let T := E.tmap (E.tmap f g) h
  let T' := E.tmap f (E.tmap g h)
  have hTl : T ≫ l₀ = pl := by
    rw [← hl₀, ← hl, ← hPQ, ← Category.assoc, E.tmap_comp, Category.comp_id]
  have hT'r : T' ≫ r₀ = pr := by
    rw [← hr₀, ← hr, ← hQR, ← Category.assoc, E.tmap_comp, Category.comp_id]
  have kPQ := E.pointUnit_pullback ι₀ hf hg hPQ hs hPQ
  have kQR := E.pointUnit_pullback ι₀ hg hh hQR hs hQR
  have kl := E.pointUnit_pullback ι₀ (f := E.tmap f g) (g := h) hPQ hh hTl hl₀ hl
  have kr := E.pointUnit_pullback ι₀ (f := f) (g := E.tmap g h) hf hQR hT'r hr₀ hr
  have key := congrArg (fun t => (Φ.compMap T l₀ pl hTl).app O ≫ (Φ.pull T).map t ≫
    E.theta (E.tmap f g) h _ _ ≫ E.emap (E.theta f g _ _) (𝟙 _)) h₀
  let ι₁ := E.pointUnit ι₀ (𝟙 pt) (𝟙 pt) hs
  let T₂ := E.tmap g h
  let α := N.assocV P Q R
  let α₀ := N.assocV pt pt pt
  let H := T ≫ α₀
  have e₂ : α ≫ T' = H := (N.assocV_naturality f g h).symm
  have hH : H ≫ r₀ = pl := by rw [Category.assoc, e₀, hTl]
  -- both sides become the inverse image of the two sides at `pt`
  have hr' : (Φ.compMap T l₀ pl hTl).app O ≫ (Φ.pull T).map (E.pointUnit ι₀ s (𝟙 pt) hl₀ ≫
        E.emap ι₁ (𝟙 _)) ≫ E.theta (E.tmap f g) h _ _ ≫ E.emap (E.theta f g _ _) (𝟙 _) =
      (E.pointUnit ι₀ pPQ h hl ≫ E.emap (E.pointUnit ι₀ f g hPQ) (𝟙 _)) ≫
        E.emap (E.emap cf cg) ch := by
    calc _ = ((Φ.compMap T l₀ pl hTl).app O ≫ (Φ.pull T).map (E.pointUnit ι₀ s (𝟙 pt) hl₀) ≫
            E.theta (E.tmap f g) h _ _) ≫
          (E.emap ((Φ.pull (E.tmap f g)).map ι₁) ((Φ.pull h).map (𝟙 _)) ≫
            E.emap (E.theta f g _ _) (𝟙 _)) :=
          slide_right (E.theta_emap (E.tmap f g) h ι₁ (𝟙 _)) _ _ _
      _ = (E.pointUnit ι₀ pPQ h hl ≫ E.emap ((Φ.compMap (E.tmap f g) s pPQ hPQ).app O) ch) ≫
          (E.emap ((Φ.pull (E.tmap f g)).map ι₁) ((Φ.pull h).map (𝟙 _)) ≫
            E.emap (E.theta f g _ _) (𝟙 _)) := congrArg (· ≫ _) kl
      _ = E.pointUnit ι₀ pPQ h hl ≫ (E.emap ((Φ.compMap (E.tmap f g) s pPQ hPQ).app O) ch ≫
          (E.emap ((Φ.pull (E.tmap f g)).map ι₁) ((Φ.pull h).map (𝟙 _)) ≫
            E.emap (E.theta f g _ _) (𝟙 _))) := Category.assoc _ _ _
      _ = E.pointUnit ι₀ pPQ h hl ≫ E.emap (E.pointUnit ι₀ f g hPQ ≫ E.emap cf cg)
          (𝟙 _ ≫ ch) := by
        rw [E.emap_emap, E.emap_emap, CategoryTheory.Functor.map_id]
        exact congrArg₂ (fun a b => _ ≫ E.emap a b) kPQ (by simp)
      _ = _ := by
        rw [← E.emap_emap]
        exact (Category.assoc _ _ _).symm
  have hl' : (Φ.compMap T l₀ pl hTl).app O ≫ (Φ.pull T).map ((Φ.compMap α₀ r₀ l₀ e₀).app O ≫
        (Φ.pull α₀).map (E.pointUnit ι₀ (𝟙 pt) s hr₀ ≫ E.emap (𝟙 _) ι₁) ≫ N.assocM _ _ _) ≫
          E.theta (E.tmap f g) h _ _ ≫ E.emap (E.theta f g _ _) (𝟙 _) =
      ((Φ.compMap α pr pl e).app O ≫ (Φ.pull α).map (E.pointUnit ι₀ f pQR hr ≫
        E.emap (𝟙 _) (E.pointUnit ι₀ g h hQR)) ≫ N.assocM _ _ _) ≫
          E.emap (E.emap cf cg) ch := by
    let X := E.pointUnit ι₀ (𝟙 pt) s hr₀ ≫ E.emap (𝟙 _) ι₁
    have inner : (Φ.compMap T' r₀ pr hT'r).app O ≫ (Φ.pull T').map X ≫
          E.theta f (E.tmap g h) _ _ ≫ E.emap (𝟙 _) (E.theta g h _ _) =
        (E.pointUnit ι₀ f pQR hr ≫ E.emap (𝟙 _) (E.pointUnit ι₀ g h hQR)) ≫
          E.emap cf (E.emap cg ch) := by
      calc _ = ((Φ.compMap T' r₀ pr hT'r).app O ≫ (Φ.pull T').map (E.pointUnit ι₀ (𝟙 pt) s hr₀) ≫
              E.theta f (E.tmap g h) _ _) ≫
            (E.emap ((Φ.pull f).map (𝟙 _)) ((Φ.pull (E.tmap g h)).map ι₁) ≫
              E.emap (𝟙 _) (E.theta g h _ _)) :=
            slide_right (E.theta_emap f (E.tmap g h) (𝟙 _) ι₁) _ _ _
        _ = (E.pointUnit ι₀ f pQR hr ≫ E.emap cf ((Φ.compMap (E.tmap g h) s pQR hQR).app O)) ≫
            (E.emap ((Φ.pull f).map (𝟙 _)) ((Φ.pull (E.tmap g h)).map ι₁) ≫
              E.emap (𝟙 _) (E.theta g h _ _)) := congrArg (· ≫ _) kr
        _ = E.pointUnit ι₀ f pQR hr ≫ (E.emap cf ((Φ.compMap (E.tmap g h) s pQR hQR).app O) ≫
            (E.emap ((Φ.pull f).map (𝟙 _)) ((Φ.pull (E.tmap g h)).map ι₁) ≫
              E.emap (𝟙 _) (E.theta g h _ _))) := Category.assoc _ _ _
        _ = E.pointUnit ι₀ f pQR hr ≫ E.emap (𝟙 _ ≫ cf)
            (E.pointUnit ι₀ g h hQR ≫ E.emap cg ch) := by
          rw [E.emap_emap, E.emap_emap, CategoryTheory.Functor.map_id]
          exact congrArg₂ (fun a b => _ ≫ E.emap a b) (by simp) kQR
        _ = _ := by
          rw [← E.emap_emap]
          exact (Category.assoc _ _ _).symm
    calc _ = ((Φ.compMap T l₀ pl hTl).app O ≫ (Φ.pull T).map ((Φ.compMap α₀ r₀ l₀ e₀).app O) ≫
            (Φ.pull T).map ((Φ.pull α₀).map X)) ≫ ((Φ.pull T).map (N.assocM _ _ _) ≫
              E.theta (E.tmap f g) h _ _ ≫ E.emap (E.theta f g _ _) (𝟙 _)) :=
          slide_three (F := Φ.pull T) _ ((Φ.compMap α₀ r₀ l₀ e₀).app O) ((Φ.pull α₀).map X)
            (N.assocM _ _ _) _
      _ = ((Φ.compMap H r₀ pl hH).app O ≫ (Φ.pull H).map X ≫
          (Φ.compMap T α₀ H rfl).app _) ≫ ((Φ.pull T).map (N.assocM _ _ _) ≫
              E.theta (E.tmap f g) h _ _ ≫ E.emap (E.theta f g _ _) (𝟙 _)) := by
        refine congrArg (· ≫ _) ?_
        rw [← reassoc_of% Φ.compMap_assoc T α₀ r₀ rfl e₀ hH hTl O]
        exact congrArg (_ ≫ ·) ((Φ.compMap T α₀ H rfl).naturality X).symm
      _ = ((Φ.compMap H r₀ pl hH).app O ≫ (Φ.pull H).map X) ≫ ((Φ.compMap α T' H e₂).app _ ≫
          (Φ.pull α).map (E.theta f (E.tmap g h) _ _ ≫ E.emap (𝟙 _) (E.theta g h _ _)) ≫
            N.assocM _ _ _) := slide_left (N.assocM_theta f g h _ _ _ rfl e₂) _ _
      _ = (Φ.compMap α pr pl e).app O ≫ ((Φ.pull α).map ((Φ.compMap T' r₀ pr hT'r).app O ≫
          (Φ.pull T').map X ≫ E.theta f (E.tmap g h) _ _ ≫ E.emap (𝟙 _) (E.theta g h _ _)) ≫
            N.assocM _ _ _) := slide_assoc (F := Φ.pull α)
              (x' := (Φ.pull T').map X) ((Φ.compMap α T' H e₂).naturality X)
              (Φ.compMap_assoc α T' r₀ e₂ hT'r hH e O) _ _
      _ = (Φ.compMap α pr pl e).app O ≫ ((Φ.pull α).map ((E.pointUnit ι₀ f pQR hr ≫
          E.emap (𝟙 _) (E.pointUnit ι₀ g h hQR)) ≫ E.emap cf (E.emap cg ch)) ≫
            N.assocM _ _ _) := by
        rw [inner]
        rfl
      _ = _ := slide_last (N.assocM_naturality cf cg ch) _ _
  rw [← cancel_mono (E.emap (E.emap cf cg) ch), ← hl', ← hr']
  exact key

variable [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]

/-- **Associated pairings in the language of moved classes.** The equation of associated pairings,
written with comparisons `θ`, `θ'` that are those of the system followed by the identity of the
factor that is not moved, is the hypothesis of `actClasses_eq_of_associated`. -/
theorem hassoc_of_components {P Q R U W W₀ : V} {μ : (E.tensor.obj P).obj Q ⟶ U}
    {μ' : (E.tensor.obj Q).obj R ⟶ W₀} {ν : (E.tensor.obj U).obj R ⟶ W}
    {ν' : (E.tensor.obj P).obj W₀ ⟶ W}
    (e : N.assocV P Q R ≫ E.tmap (𝟙 P) μ' ≫ ν' = E.tmap μ (𝟙 R) ≫ ν)
    {A : M P} {B : M Q} {C : M R} {AB : M U} {BC : M W₀} {Z Z' : M W} (α : Z ⟶ Z')
    (x : ∀ n, Ext.{w} ((Φ.pull μ).obj AB) (((E.ext P Q).obj A).obj B) n)
    (y : ∀ n, Ext.{w} ((Φ.pull ν).obj Z) (((E.ext U R).obj AB).obj C) n)
    (x' : ∀ n, Ext.{w} ((Φ.pull μ').obj BC) (((E.ext Q R).obj B).obj C) n)
    (y' : ∀ n, Ext.{w} ((Φ.pull ν').obj Z') (((E.ext P W₀).obj A).obj BC) n)
    (h : gradedComp (gradedPre ((Φ.compMap (E.tmap μ (𝟙 R)) ν _ rfl).app Z)
          (gradedPost (gradedMap (Φ.pull (E.tmap μ (𝟙 R))) y)
            (E.theta μ (𝟙 R) AB C ≫ E.emap (𝟙 _) ((Φ.idMap R).app C))))
          (gradedMap ((E.ext _ R).flip.obj C) x) =
      gradedPre ((Φ.pull (E.tmap μ (𝟙 R) ≫ ν)).map α ≫
          (Φ.compMap (N.assocV P Q R) (E.tmap (𝟙 P) μ' ≫ ν') _ e).app Z')
        (gradedPost (gradedMap (Φ.pull (N.assocV P Q R))
          (gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 P) μ') ν' _ rfl).app Z')
            (gradedPost (gradedMap (Φ.pull (E.tmap (𝟙 P) μ')) y')
              (E.theta (𝟙 P) μ' A BC ≫ E.emap ((Φ.idMap P).app A) (𝟙 _))))
            (gradedMap ((E.ext P _).obj A) x'))) (N.assocM A B C))) :
    gradedComp (gradedPre ((Φ.compMap (E.tmap μ (𝟙 R)) ν _ rfl).app Z)
        (gradedMap (Φ.pull (E.tmap μ (𝟙 R))) y))
        (gradedPre (E.theta μ (𝟙 R) AB C) (E.extClasses x (gradedOf ((Φ.idMap R).app C)))) =
      gradedPre ((Φ.pull (E.tmap μ (𝟙 R) ≫ ν)).map α ≫
          (Φ.compMap (N.assocV P Q R) (E.tmap (𝟙 P) μ' ≫ ν') _ e).app Z')
        (gradedPost (gradedMap (Φ.pull (N.assocV P Q R))
          (gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 P) μ') ν' _ rfl).app Z')
            (gradedMap (Φ.pull (E.tmap (𝟙 P) μ')) y'))
            (gradedPre (E.theta (𝟙 P) μ' A BC)
              (E.extClasses (gradedOf ((Φ.idMap P).app A)) x')))) (N.assocM A B C)) := by
  rw [E.gradedPre_theta_extClasses_idMap_right, E.gradedPre_theta_extClasses_idMap_left,
    ← gradedPost_gradedComp, ← gradedPost_gradedComp, gradedPre_gradedPost,
    gradedPre_gradedPost]
  exact h

end AssociatorSystem

end LanglandsSatake

end
