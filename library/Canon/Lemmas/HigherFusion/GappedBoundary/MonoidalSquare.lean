import Canon.Lemmas.BraidedDualizability.ThreeCells.ProductBraiding
import Canon.Lemmas.HigherFusion.GappedBoundary.MultiplicationInterchange

/-!
# Braidings from two compatible products

Let a monoidal category `P` be equivalent by a monoidal functor to the pairs of objects of `D`
and carry a monoidal functor to `D` (a second product), with sections on both sides. Then `D` is
braided, the second product is the tensor product, and comparing the two products of four objects
is the interchange of the middle factors.

## Main results

* `HigherFusion.exists_braided_of_sections`
-/

universe v u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

namespace HigherFusion

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]
  {P₁ : Type u₁} [Category.{v₁} P₁] [MonoidalCategory P₁]

/-- A multiplicative family on the values of a monoidal equivalence extends to all objects. -/
theorem exists_extension (c : P₁ ⥤ D) [c.Monoidal] [c.IsEquivalence] (F : D ⥤ D)
    (ν : ∀ A B, F.obj A ⊗ F.obj B ⟶ F.obj (A ⊗ B))
    (hν : ∀ {A A' B B' : D} (f : A ⟶ A') (g : B ⟶ B'),
      (F.map f ⊗ₘ F.map g) ≫ ν A' B' = ν A B ≫ F.map (f ⊗ₘ g))
    (φ : c ⋙ F ≅ c)
    (hφ : ∀ T T', ν (c.obj T) (c.obj T') ≫ F.map (μ c T T') ≫ φ.hom.app (T ⊗ T') =
      (φ.hom.app T ⊗ₘ φ.hom.app T') ≫ μ c T T') :
    ∃ l : ∀ A, F.obj A ≅ A, (∀ {A A' : D} (f : A ⟶ A'), F.map f ≫ (l A').hom = (l A).hom ≫ f) ∧
      (∀ A A', ν A A' ≫ (l (A ⊗ A')).hom = (l A).hom ⊗ₘ (l A').hom) ∧
      ∀ T, (l (c.obj T)).hom = φ.hom.app T := by
  let ψ := ((Functor.whiskeringLeft P₁ D D).obj c).preimageIso (φ ≪≫ c.rightUnitor.symm :
    c ⋙ F ≅ c ⋙ 𝟭 D)
  have hψ : ∀ T, ψ.hom.app (c.obj T) = φ.hom.app T := fun T => by
    have h := congrArg (fun t => t.app T) (((Functor.whiskeringLeft P₁ D D).obj c).map_preimage
      (φ ≪≫ c.rightUnitor.symm : c ⋙ F ≅ c ⋙ 𝟭 D).hom)
    exact h.trans (Category.comp_id _)
  refine ⟨fun A => ψ.app A, fun f => ψ.hom.naturality f, fun A A' => ?_, hψ⟩
  have key : ∀ T T', ν (c.obj T) (c.obj T') ≫ ψ.hom.app (c.obj T ⊗ c.obj T') =
      ψ.hom.app (c.obj T) ⊗ₘ ψ.hom.app (c.obj T') := fun T T' => by
    rw [← cancel_mono (μ c T T'), Category.assoc, hψ, hψ, ← hφ]
    refine congrArg (_ ≫ ·) ?_
    exact ((ψ.hom.naturality (μ c T T')).symm.trans (congrArg (_ ≫ ·) (hψ _)))
  have hn := hν (c.objObjPreimageIso A).hom (c.objObjPreimageIso A').hom
  have h₁ := ψ.hom.naturality (c.objObjPreimageIso A).hom
  have h₂ := ψ.hom.naturality (c.objObjPreimageIso A').hom
  have h₃ := ψ.hom.naturality ((c.objObjPreimageIso A).hom ⊗ₘ (c.objObjPreimageIso A').hom)
  simp only [Functor.id_map, Functor.id_obj] at h₁ h₂ h₃
  rw [← cancel_epi (MonoidalCategory.tensorIso (F.mapIso (c.objObjPreimageIso A))
    (F.mapIso (c.objObjPreimageIso A'))).hom]
  simp only [MonoidalCategory.tensorIso_hom, Functor.mapIso_hom, Iso.app_hom]
  rw [reassoc_of% hn, h₃, reassoc_of% (key _ _), tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, h₁, h₂]

/-- A natural multiplicative unit of a multiplication agrees with its unit. -/
theorem unit_eq_of_tensor (F : D ⥤ D) (ν : F.obj (𝟙_ D) ⊗ F.obj (𝟙_ D) ⟶ F.obj (𝟙_ D ⊗ 𝟙_ D))
    (e : 𝟙_ D ≅ F.obj (𝟙_ D)) (l : ∀ A, F.obj A ≅ A)
    (hl : F.map (λ_ (𝟙_ D)).hom ≫ (l (𝟙_ D)).hom = (l (𝟙_ D ⊗ 𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).hom)
    (hlm : ν ≫ (l (𝟙_ D ⊗ 𝟙_ D)).hom = (l (𝟙_ D)).hom ⊗ₘ (l (𝟙_ D)).hom)
    (he : (e.hom ⊗ₘ e.hom) ≫ ν ≫ F.map (λ_ (𝟙_ D)).hom = (λ_ (𝟙_ D)).hom ≫ e.hom) :
    e.hom ≫ (l (𝟙_ D)).hom = 𝟙 _ := by
  let w := e ≪≫ l (𝟙_ D)
  have h : (w.hom ⊗ₘ w.hom) ≫ (λ_ (𝟙_ D)).hom = (λ_ (𝟙_ D)).hom ≫ w.hom := by
    simp only [w, Iso.trans_hom]
    rw [← tensorHom_comp_tensorHom, Category.assoc, ← hlm, Category.assoc, ← hl, reassoc_of% he]
  rw [tensorHom_def, Category.assoc, leftUnitor_naturality, ← Category.assoc,
    cancel_mono] at h
  have h' : w.hom ▷ 𝟙_ D ≫ (ρ_ (𝟙_ D)).hom = (ρ_ (𝟙_ D)).hom := by rw [← unitors_equal]; exact h
  rw [rightUnitor_naturality] at h'
  exact (cancel_epi (ρ_ (𝟙_ D)).hom).1 (h'.trans (Category.comp_id _).symm)

variable {P₂ : Type u₂} [Category.{v₂} P₂] [MonoidalCategory P₂]

/-- A monoidal comparison, inverted. -/
theorem inv_tensor {F F' : P₁ ⥤ D} [F.LaxMonoidal] (e : F ≅ F') (T T' : P₁)
    {m : F'.obj T ⊗ F'.obj T' ⟶ F'.obj (T ⊗ T')}
    (h : μ F T T' ≫ e.hom.app (T ⊗ T') = (e.hom.app T ⊗ₘ e.hom.app T') ≫ m) :
    (e.inv.app T ⊗ₘ e.inv.app T') ≫ μ F T T' = m ≫ e.inv.app (T ⊗ T') := by
  rw [← cancel_mono (e.hom.app (T ⊗ T')), Category.assoc, Category.assoc, h,
    Iso.inv_hom_id_app, Category.comp_id, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_app,
    Iso.inv_hom_id_app, id_tensorHom_id, Category.id_comp]

omit [MonoidalCategory D] in
/-- A composite along a section is natural. -/
theorem section_natural {E : Type u₂} [Category.{v₂} E] (Ψ : E ⥤ D) {X X' Y Y' : E}
    {i : X ⟶ X'} {m : Ψ.obj X ⟶ Ψ.obj X'} (hm : m = Ψ.map i) {j : Y ⟶ Y'}
    {G G' H H' : D} (w : X ⟶ Y) (w' : X' ⟶ Y') (t : Ψ.obj Y ⟶ G) (t' : Ψ.obj Y' ⟶ G')
    {g : G ⟶ G'} {h : H ⟶ H'} {k : G ⟶ H} {k' : G' ⟶ H'} (hw : i ≫ w' = w ≫ j)
    (ht : Ψ.map j ≫ t' = t ≫ g) (hk : g ≫ k' = k ≫ h) :
    m ≫ Ψ.map w' ≫ t' ≫ k' = (Ψ.map w ≫ t ≫ k) ≫ h := by
  rw [hm, ← Ψ.map_comp_assoc, hw, Ψ.map_comp_assoc, reassoc_of% ht, hk]
  simp only [Category.assoc]

/-- A composite along a section is monoidal. -/
theorem section_tensor (S : P₂ ⥤ D × D) [S.LaxMonoidal] (Ψ : D × D ⥤ D) [Ψ.LaxMonoidal]
    (L : P₂ ⥤ D) [L.LaxMonoidal] (θ : S ⋙ Ψ ≅ L)
    (hθ : ∀ T T' : P₂, (θ.hom.app T ⊗ₘ θ.hom.app T') ≫ μ L T T' =
      μ Ψ (S.obj T) (S.obj T') ≫ Ψ.map (μ S T T') ≫ θ.hom.app (T ⊗ T'))
    (s : P₁ ⥤ P₂) [s.LaxMonoidal] (c : P₁ ⥤ D) [c.LaxMonoidal] {T T' : P₁} {x x' x'' y : D × D}
    (w : x ⟶ S.obj (s.obj T)) (w' : x' ⟶ S.obj (s.obj T'))
    (w'' : x'' ⟶ S.obj (s.obj (T ⊗ T'))) (i : x ⊗ x' ⟶ y) (j : y ⟶ x'')
    {k : L.obj (s.obj T) ⟶ c.obj T} {k' : L.obj (s.obj T') ⟶ c.obj T'}
    (k'' : L.obj (s.obj (T ⊗ T')) ⟶ c.obj (T ⊗ T'))
    (hw : (w ⊗ₘ w') ≫ μ S (s.obj T) (s.obj T') ≫ S.map (μ s T T') = (i ≫ j) ≫ w'')
    (hk : μ (s ⋙ L) T T' ≫ k'' = (k ⊗ₘ k') ≫ μ c T T') :
    (μ Ψ x x' ≫ Ψ.map i) ≫ Ψ.map j ≫ Ψ.map w'' ≫ θ.hom.app (s.obj (T ⊗ T')) ≫ k'' =
      ((Ψ.map w ≫ θ.hom.app (s.obj T) ≫ k) ⊗ₘ (Ψ.map w' ≫ θ.hom.app (s.obj T') ≫ k')) ≫
        μ c T T' := by
  have hn := θ.hom.naturality (μ s T T')
  simp only [Functor.comp_map] at hn
  rw [comp_μ, Category.assoc] at hk
  simp only [← tensorHom_comp_tensorHom, Category.assoc]
  rw [← hk, reassoc_of% (hθ (s.obj T) (s.obj T')), ← reassoc_of% hn, μ_natural_assoc,
    ← Ψ.map_comp_assoc, ← Ψ.map_comp_assoc, ← Ψ.map_comp_assoc, ← Ψ.map_comp_assoc,
    Category.assoc (w ⊗ₘ w'), hw]

/-- **Eckmann–Hilton.** A monoidal category of pairs with a second product and two unit sections
makes the target braided so that the second product is the tensor product and comparing the two
products is the interchange. -/
theorem exists_braided_of_sections (S₁ S₂ L : P₂ ⥤ D) [S₁.Monoidal] [S₂.Monoidal] [L.Monoidal]
    [(S₁.prod' S₂).IsEquivalence] (c : P₁ ⥤ D) [c.Monoidal] [c.IsEquivalence]
    (s s' : P₁ ⥤ P₂) [s.Monoidal] [s'.Monoidal]
    (a : s ⋙ S₁ ≅ c) (b : s ⋙ S₂ ≅ (Functor.const P₁).obj (𝟙_ D)) (k : s ⋙ L ≅ c)
    (a' : s' ⋙ S₂ ≅ c) (b' : s' ⋙ S₁ ≅ (Functor.const P₁).obj (𝟙_ D)) (k' : s' ⋙ L ≅ c)
    (ha : ∀ T T', μ (s ⋙ S₁) T T' ≫ a.hom.app (T ⊗ T') =
      (a.hom.app T ⊗ₘ a.hom.app T') ≫ μ c T T')
    (hb : ∀ T T', μ (s ⋙ S₂) T T' ≫ b.hom.app (T ⊗ T') =
      (b.hom.app T ⊗ₘ b.hom.app T') ≫ (λ_ (𝟙_ D)).hom)
    (hk : ∀ T T', μ (s ⋙ L) T T' ≫ k.hom.app (T ⊗ T') =
      (k.hom.app T ⊗ₘ k.hom.app T') ≫ μ c T T')
    (ha' : ∀ T T', μ (s' ⋙ S₂) T T' ≫ a'.hom.app (T ⊗ T') =
      (a'.hom.app T ⊗ₘ a'.hom.app T') ≫ μ c T T')
    (hb' : ∀ T T', μ (s' ⋙ S₁) T T' ≫ b'.hom.app (T ⊗ T') =
      (b'.hom.app T ⊗ₘ b'.hom.app T') ≫ (λ_ (𝟙_ D)).hom)
    (hk' : ∀ T T', μ (s' ⋙ L) T T' ≫ k'.hom.app (T ⊗ T') =
      (k'.hom.app T ⊗ₘ k'.hom.app T') ≫ μ c T T') :
    ∃ (br : BraidedCategory D) (η : S₁.prod' S₂ ⋙ tensor D ≅ L),
      (∀ U V, letI := br; (η.hom.app U ⊗ₘ η.hom.app V) ≫ μ L U V =
        tensorμ (S₁.obj U) (S₂.obj U) (S₁.obj V) (S₂.obj V) ≫
          (μ S₁ U V ⊗ₘ μ S₂ U V) ≫ η.hom.app (U ⊗ V)) ∧
      (∀ T, η.hom.app (s.obj T) ≫ k.hom.app T =
        (a.hom.app T ⊗ₘ b.hom.app T) ≫ (ρ_ (c.obj T)).hom) ∧
      (∀ T, η.hom.app (s'.obj T) ≫ k'.hom.app T =
        (b'.hom.app T ⊗ₘ a'.hom.app T) ≫ (λ_ (c.obj T)).hom) := by
  let S := S₁.prod' S₂
  obtain ⟨G, _, z, hz⟩ := BraidedDualizability.ThreeCells.exists_monoidal_inverse S
  let Ψ := G ⋙ L
  let u : S ⋙ G ≅ 𝟭 P₂ := NatIso.ofComponents
    (fun T => S.preimageIso (z.app (S.obj T)))
    (fun {T T'} f => S.map_injective ((S.map_comp _ _).trans
      ((congrArg (_ ≫ ·) (S.map_preimage _)).trans ((z.hom.naturality (S.map f)).trans
        ((congrArg (· ≫ _) (S.map_preimage _).symm).trans (S.map_comp _ _).symm)))))
  have hu : ∀ T T' : P₂, (u.hom.app T ⊗ₘ u.hom.app T') =
      μ G (S.obj T) (S.obj T') ≫ G.map (μ S T T') ≫ u.hom.app (T ⊗ T') := fun T T' => by
    refine S.map_injective ((cancel_epi (μ S _ _)).1 ?_)
    have hn := z.hom.naturality (μ S T T')
    simp only [Functor.comp_map, Functor.id_map] at hn
    rw [← μ_natural]
    simp only [u, NatIso.ofComponents_hom_app, Functor.preimageIso_hom, Functor.map_comp,
      Functor.map_preimage, Iso.app_hom]
    rw [hn]
    exact (congrArg (· ≫ μ S T T') (hz (S.obj T) (S.obj T')).symm).trans
      (by simp only [Category.assoc]; rfl)
  let θ : S ⋙ Ψ ≅ L := (Functor.associator S G L).symm ≪≫ Functor.isoWhiskerRight u L ≪≫
    L.leftUnitor
  have hθ₀ : ∀ T, θ.hom.app T = L.map (u.hom.app T) := fun T => by
    simp only [θ, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.leftUnitor_hom_app, Functor.associator_inv_app]
    exact (Category.id_comp _).trans (Category.comp_id _)
  have hθ : ∀ T T' : P₂, (θ.hom.app T ⊗ₘ θ.hom.app T') ≫ μ L T T' =
      μ Ψ (S.obj T) (S.obj T') ≫ Ψ.map (μ S T T') ≫ θ.hom.app (T ⊗ T') := fun T T' => by
    rw [hθ₀, hθ₀, hθ₀]
    refine (μ_natural L (u.hom.app T) (u.hom.app T')).trans
      ((congrArg (fun m => μ L _ _ ≫ L.map m) (hu T T')).trans ?_)
    simp only [Ψ, comp_μ, Functor.map_comp, Category.assoc, Functor.comp_map]
    rfl
  have hl := exists_extension c
    { obj := fun A => Ψ.obj (A, 𝟙_ D), map := fun f => Ψ.map (Prod.mkHom f (𝟙 _)) }
    (fun A B => μ Ψ (A, 𝟙_ D) (B, 𝟙_ D) ≫ Ψ.map (Prod.mkHom (𝟙 (A ⊗ B)) (λ_ (𝟙_ D)).hom))
    (fun {A A' B B'} f g => by
      dsimp only
      rw [μ_natural_assoc, Category.assoc, ← Ψ.map_comp, ← Ψ.map_comp]
      congr 2
      ext <;> simp)
    (NatIso.ofComponents (fun T => Ψ.mapIso
        (Iso.prod (a.app T) (b.app T) : S.obj (s.obj T) ≅ (c.obj T, 𝟙_ D)).symm ≪≫
        θ.app (s.obj T) ≪≫ k.app T)
      (fun {T T'} f => section_natural Ψ (j := S.map (s.map f)) rfl
        (Iso.prod (a.app T) (b.app T)).inv (Iso.prod (a.app T') (b.app T')).inv _ _
        (Prod.ext (a.inv.naturality f) (b.inv.naturality f)) (θ.hom.naturality (s.map f))
        (k.hom.naturality f)))
    (fun T T' => section_tensor S Ψ L θ hθ s c (Iso.prod (a.app T) (b.app T)).inv
      (Iso.prod (a.app T') (b.app T')).inv (Iso.prod (a.app (T ⊗ T')) (b.app (T ⊗ T'))).inv
      (Prod.mkHom (𝟙 (c.obj T ⊗ c.obj T')) (λ_ (𝟙_ D)).hom) (Prod.mkHom (μ c T T') (𝟙 (𝟙_ D)))
      (k.hom.app (T ⊗ T'))
      (Prod.ext (by simpa [S, comp_μ] using inv_tensor a T T' (ha T T'))
        (by simpa [S, comp_μ] using inv_tensor b T T' (hb T T'))) (hk T T'))
  have hr := exists_extension c
    { obj := fun A => Ψ.obj (𝟙_ D, A), map := fun f => Ψ.map (Prod.mkHom (𝟙 _) f) }
    (fun A B => μ Ψ (𝟙_ D, A) (𝟙_ D, B) ≫ Ψ.map (Prod.mkHom (λ_ (𝟙_ D)).hom (𝟙 (A ⊗ B))))
    (fun {A A' B B'} f g => by
      dsimp only
      rw [μ_natural_assoc, Category.assoc, ← Ψ.map_comp, ← Ψ.map_comp]
      congr 2
      ext <;> simp)
    (NatIso.ofComponents (fun T => Ψ.mapIso
        (Iso.prod (b'.app T) (a'.app T) : S.obj (s'.obj T) ≅ (𝟙_ D, c.obj T)).symm ≪≫
        θ.app (s'.obj T) ≪≫ k'.app T)
      (fun {T T'} f => section_natural Ψ (j := S.map (s'.map f)) rfl
        (Iso.prod (b'.app T) (a'.app T)).inv (Iso.prod (b'.app T') (a'.app T')).inv _ _
        (Prod.ext (b'.inv.naturality f) (a'.inv.naturality f)) (θ.hom.naturality (s'.map f))
        (k'.hom.naturality f)))
    (fun T T' => section_tensor S Ψ L θ hθ s' c (Iso.prod (b'.app T) (a'.app T)).inv
      (Iso.prod (b'.app T') (a'.app T')).inv (Iso.prod (b'.app (T ⊗ T')) (a'.app (T ⊗ T'))).inv
      (Prod.mkHom (λ_ (𝟙_ D)).hom (𝟙 (c.obj T ⊗ c.obj T'))) (Prod.mkHom (𝟙 (𝟙_ D)) (μ c T T'))
      (k'.hom.app (T ⊗ T'))
      (Prod.ext (by simpa [S, comp_μ] using inv_tensor b' T T' (hb' T T'))
        (by simpa [S, comp_μ] using inv_tensor a' T T' (ha' T T'))) (hk' T T'))
  obtain ⟨l, hln, hlm, hlc⟩ := hl
  obtain ⟨r, hrn, hrm, hrc⟩ := hr
  have he : ∀ (q : (𝟙_ D, 𝟙_ D) ⊗ (𝟙_ D, 𝟙_ D) ⟶ (𝟙_ D, 𝟙_ D)),
      q = (λ_ ((𝟙_ D, 𝟙_ D) : D × D)).hom → (ε Ψ ⊗ₘ ε Ψ) ≫ μ Ψ (𝟙_ D, 𝟙_ D) (𝟙_ D, 𝟙_ D) ≫
        Ψ.map q = (λ_ (𝟙_ D)).hom ≫ ε Ψ := fun q hq => by
    rw [hq, tensorHom_def', Category.assoc, ← leftUnitor_naturality]
    exact congrArg (_ ≫ ·) (left_unitality Ψ (𝟙_ D, 𝟙_ D)).symm
  let U : Multiplication.Units Ψ :=
    { left := l
      right := r
      left_natural := hln
      right_natural := hrn
      left_tensor := fun A A' => (Category.assoc _ _ _).symm.trans (hlm A A')
      right_tensor := fun B B' => (Category.assoc _ _ _).symm.trans (hrm B B')
      left_unit := unit_eq_of_tensor _ _ (Functor.Monoidal.εIso Ψ) l (hln (λ_ (𝟙_ D)).hom)
        (hlm _ _) (by
          simp only [Functor.Monoidal.εIso_hom, Category.assoc, ← Ψ.map_comp]
          exact he _ (Prod.ext (Category.id_comp _) (Category.comp_id _)))
      right_unit := unit_eq_of_tensor _ _ (Functor.Monoidal.εIso Ψ) r (hrn (λ_ (𝟙_ D)).hom)
        (hrm _ _) (by
          simp only [Functor.Monoidal.εIso_hom, Category.assoc, ← Ψ.map_comp]
          exact he _ (Prod.ext (Category.comp_id _) (Category.id_comp _))) }
  refine ⟨U.braided, NatIso.ofComponents
    (fun T => U.comparison (S₁.obj T) (S₂.obj T) ≪≫ θ.app T) (fun {T T'} f => ?_),
    fun X Y => ?_, fun T => ?_, fun T => ?_⟩
  · exact ((reassoc_of% (U.comparison_naturality (S₁.map f) (S₂.map f))) (θ.hom.app T')).trans
      ((congrArg (_ ≫ ·) (θ.hom.naturality f)).trans (Category.assoc _ _ _).symm)
  · let := U.braided
    simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.app_hom]
    rw [← tensorHom_comp_tensorHom, Category.assoc, hθ X Y]
    refine ((reassoc_of% (U.interchange (S₁.obj X) (S₂.obj X) (S₁.obj Y) (S₂.obj Y))) _).trans
      (congrArg (_ ≫ ·) ?_)
    have hμ : μ S X Y = Prod.mkHom (μ S₁ X Y) (μ S₂ X Y) := by ext <;> simp [S]
    rw [hμ]
    exact ((reassoc_of% (U.comparison_naturality (μ S₁ X Y) (μ S₂ X Y)))
      (θ.hom.app (X ⊗ Y))).symm
  · simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.app_hom, Category.assoc]
    rw [← U.comparison_left, reassoc_of% (U.comparison_naturality (B' := 𝟙_ D) (a.hom.app T)
      (b.hom.app T))]
    refine congrArg (_ ≫ ·) ?_
    show _ = Ψ.map _ ≫ (l (c.obj T)).hom
    rw [hlc]
    simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
    rw [← Ψ.map_comp_assoc]
    refine ((congrArg (fun m => m ≫ θ.hom.app (s.obj T) ≫ k.hom.app T) ?_).trans
      (Category.id_comp _)).symm
    exact (congrArg Ψ.map (Prod.ext (Iso.hom_inv_id_app a T) (Iso.hom_inv_id_app b T))).trans
      (Ψ.map_id _)
  · simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.app_hom, Category.assoc]
    rw [← U.comparison_right, reassoc_of% (U.comparison_naturality (A' := 𝟙_ D) (b'.hom.app T)
      (a'.hom.app T))]
    refine congrArg (_ ≫ ·) ?_
    show _ = Ψ.map _ ≫ (r (c.obj T)).hom
    rw [hrc]
    simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
    rw [← Ψ.map_comp_assoc]
    refine ((congrArg (fun m => m ≫ θ.hom.app (s'.obj T) ≫ k'.hom.app T) ?_).trans
      (Category.id_comp _)).symm
    exact (congrArg Ψ.map (Prod.ext (Iso.hom_inv_id_app b' T) (Iso.hom_inv_id_app a' T))).trans
      (Ψ.map_id _)

end HigherFusion
