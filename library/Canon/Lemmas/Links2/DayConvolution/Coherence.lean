import Canon.Published2.DayConvolution.Structure

/-!
# Coherence of the structure isomorphisms of Day convolution

The structure isomorphisms of Day convolution are natural and satisfy the pentagon, the triangle and
the hexagon identities. All is checked on products of elements.
-/

universe v u

namespace Published2.DayConvolution

open CategoryTheory MonoidalCategory Opposite
open CategoryTheory.Linear (LeftModule DayConvolution yonedaModule)

variable {k : Type v} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {F F' G G' H H' K : LeftModule k C}

section Braiding

variable [BraidedCategory C]

/-- The braiding on a product. -/
theorem ap_braiding (d : DayConvolution k F G) (d' : DayConvolution k G F) {X Y : C}
    (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)) :
    ap (braiding d d').hom (tmul d f g) = res d'.obj (β_ X Y).hom (tmul d' g f) :=
  lift_tmul _ _ _ _

/-- The braiding is natural. -/
theorem braiding_naturality (d : DayConvolution k F G) (d' : DayConvolution k G F)
    (e : DayConvolution k F' G') (e' : DayConvolution k G' F') (a : F ⟶ F') (b : G ⟶ G') :
    map d e a b ≫ (braiding e e').hom = (braiding d d').hom ≫ map d' e' b a :=
  hom_ext d fun _ _ _ _ => by
    rw [ap_comp, ap_map, ap_braiding, ap_comp, ap_braiding, ap_res, ap_map]

end Braiding

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The left unitor on a product. -/
theorem ap_leftUnitor (d : DayConvolution k ((yonedaModule k C).obj (𝟙_ C)) F) {X Y : C}
    (u : ((yonedaModule k C).obj (𝟙_ C)).obj.obj (op X)) (f : F.obj.obj (op Y)) :
    ap (leftUnitor d).hom (tmul d u f) = res F (toHom u ▷ Y ≫ (λ_ Y).hom) f :=
  lift_tmul _ _ _ _

/-- The right unitor on a product. -/
theorem ap_rightUnitor (d : DayConvolution k F ((yonedaModule k C).obj (𝟙_ C))) {X Y : C}
    (f : F.obj.obj (op X)) (u : ((yonedaModule k C).obj (𝟙_ C)).obj.obj (op Y)) :
    ap (rightUnitor d).hom (tmul d f u) = res F (X ◁ toHom u ≫ (ρ_ X).hom) f :=
  lift_tmul _ _ _ _

/-- The associator on a product. -/
theorem ap_associator (d : DayConvolution k F G) (e : DayConvolution k d.obj H)
    (d' : DayConvolution k G H) (e' : DayConvolution k F d'.obj) {X Y Z : C}
    (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)) (h : H.obj.obj (op Z)) :
    ap (associator d e d' e').hom (tmul e (tmul d f g) h) =
      res e'.obj (α_ X Y Z).hom (tmul e' f (tmul d' g h)) :=
  liftLeft_tmul _ _ _ _ _ _

/-- The left unitor is natural. -/
theorem leftUnitor_naturality (d : DayConvolution k ((yonedaModule k C).obj (𝟙_ C)) F)
    (d' : DayConvolution k ((yonedaModule k C).obj (𝟙_ C)) F') (a : F ⟶ F') :
    map d d' (𝟙 _) a ≫ (leftUnitor d').hom = (leftUnitor d).hom ≫ a :=
  hom_ext d fun _ _ _ _ => by
    rw [ap_comp, ap_map, ap_leftUnitor, ap_comp, ap_leftUnitor, ap_res, ap_id]

/-- The right unitor is natural. -/
theorem rightUnitor_naturality (d : DayConvolution k F ((yonedaModule k C).obj (𝟙_ C)))
    (d' : DayConvolution k F' ((yonedaModule k C).obj (𝟙_ C))) (a : F ⟶ F') :
    map d d' a (𝟙 _) ≫ (rightUnitor d').hom = (rightUnitor d).hom ≫ a :=
  hom_ext d fun _ _ _ _ => by
    rw [ap_comp, ap_map, ap_rightUnitor, ap_comp, ap_rightUnitor, ap_res, ap_id]

/-- The associator is natural. -/
theorem associator_naturality (d₁ : DayConvolution k F G) (e₁ : DayConvolution k d₁.obj H)
    (d₁' : DayConvolution k G H) (e₁' : DayConvolution k F d₁'.obj) (d₂ : DayConvolution k F' G')
    (e₂ : DayConvolution k d₂.obj H') (d₂' : DayConvolution k G' H')
    (e₂' : DayConvolution k F' d₂'.obj) (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H') :
    map e₁ e₂ (map d₁ d₂ a b) c ≫ (associator d₂ e₂ d₂' e₂').hom =
      (associator d₁ e₁ d₁' e₁').hom ≫ map e₁' e₂' a (map d₁' d₂' b c) :=
  hom_ext_left d₁ e₁ fun _ _ _ _ _ _ => by
    rw [ap_comp, ap_map, ap_map, ap_associator, ap_comp, ap_associator, ap_res, ap_map, ap_map]

/-- The triangle identity. -/
theorem triangle (d : DayConvolution k F ((yonedaModule k C).obj (𝟙_ C)))
    (e : DayConvolution k d.obj G) (d' : DayConvolution k ((yonedaModule k C).obj (𝟙_ C)) G)
    (e' : DayConvolution k F d'.obj) (m : DayConvolution k F G) :
    (associator d e d' e').hom ≫ map e' m (𝟙 F) (leftUnitor d').hom =
      map e m (rightUnitor d).hom (𝟙 G) :=
  hom_ext_left d e fun X Y Z f u g => by
    rw [ap_comp, ap_associator, ap_res, ap_map, ap_map, ap_leftUnitor, ap_rightUnitor, ap_id, ap_id,
      tmul_res_left, tmul_res_right, ← res_comp]
    congr 2
    simp

/-- The pentagon identity. -/
theorem pentagon (d₁₂ : DayConvolution k F G) (d₁₂₃ : DayConvolution k d₁₂.obj H)
    (t₁ : DayConvolution k d₁₂₃.obj K) (d₂₃ : DayConvolution k G H)
    (d₁₂₃' : DayConvolution k F d₂₃.obj) (t₂ : DayConvolution k d₁₂₃'.obj K)
    (d₂₃₄ : DayConvolution k d₂₃.obj K) (t₃ : DayConvolution k F d₂₃₄.obj)
    (d₃₄ : DayConvolution k H K) (d₂₃₄' : DayConvolution k G d₃₄.obj)
    (t₄ : DayConvolution k F d₂₃₄'.obj) (t₅ : DayConvolution k d₁₂.obj d₃₄.obj) :
    map t₁ t₂ (associator d₁₂ d₁₂₃ d₂₃ d₁₂₃').hom (𝟙 K) ≫
        (associator d₁₂₃' t₂ d₂₃₄ t₃).hom ≫ map t₃ t₄ (𝟙 F) (associator d₂₃ d₂₃₄ d₃₄ d₂₃₄').hom =
      (associator d₁₂₃ t₁ d₃₄ t₅).hom ≫ (associator d₁₂ t₅ d₂₃₄' t₄).hom :=
  hom_ext_four d₁₂ d₁₂₃ t₁ fun X Y Z W f g h l => by
    rw [ap_comp, ap_map, ap_associator, ap_id, tmul_res_left, ap_res, ap_comp, ap_associator,
      ap_res, ap_map, ap_associator, ap_id, tmul_res_right, ap_comp, ap_associator, ap_res,
      ap_associator, ← res_comp, ← res_comp, ← res_comp]
    congr 2
    simp

/-- The inverse of the associator on a product. -/
theorem ap_associator_inv (d : DayConvolution k F G) (e : DayConvolution k d.obj H)
    (d' : DayConvolution k G H) (e' : DayConvolution k F d'.obj) {X Y Z : C}
    (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)) (h : H.obj.obj (op Z)) :
    ap (associator d e d' e').inv (tmul e' f (tmul d' g h)) =
      res e.obj (α_ X Y Z).inv (tmul e (tmul d f g) h) :=
  liftRight_tmul _ _ _ _ _ _

variable [BraidedCategory C]

/-- The hexagon identity for the braiding of a factor with two others. -/
theorem hexagon_forward (fg : DayConvolution k F G) (fg_h : DayConvolution k fg.obj H)
    (gh : DayConvolution k G H) (f_gh : DayConvolution k F gh.obj)
    (gh_f : DayConvolution k gh.obj F) (hf : DayConvolution k H F) (g_hf : DayConvolution k G hf.obj)
    (gf : DayConvolution k G F) (gf_h : DayConvolution k gf.obj H) (fh : DayConvolution k F H)
    (g_fh : DayConvolution k G fh.obj) :
    (associator fg fg_h gh f_gh).hom ≫ (braiding f_gh gh_f).hom ≫
        (associator gh gh_f hf g_hf).hom =
      map fg_h gf_h (braiding fg gf).hom (𝟙 H) ≫ (associator gf gf_h fh g_fh).hom ≫
        map g_fh g_hf (𝟙 G) (braiding fh hf).hom :=
  hom_ext_left fg fg_h fun X Y Z f g h => by
    rw [ap_comp, ap_associator, ap_res, ap_comp, ap_braiding, ap_res, ap_associator, ap_comp,
      ap_map, ap_braiding, ap_id, tmul_res_left, ap_res, ap_comp, ap_associator, ap_res, ap_map,
      ap_braiding, ap_id, tmul_res_right, ← res_comp, ← res_comp, ← res_comp, ← res_comp,
      Category.assoc, Category.assoc, BraidedCategory.hexagon_forward]

/-- The hexagon identity for the braiding of two factors with a third. -/
theorem hexagon_reverse (gh : DayConvolution k G H) (f_gh : DayConvolution k F gh.obj)
    (fg : DayConvolution k F G) (fg_h : DayConvolution k fg.obj H)
    (h_fg : DayConvolution k H fg.obj) (hf : DayConvolution k H F) (hf_g : DayConvolution k hf.obj G)
    (hg : DayConvolution k H G) (f_hg : DayConvolution k F hg.obj) (fh : DayConvolution k F H)
    (fh_g : DayConvolution k fh.obj G) :
    (associator fg fg_h gh f_gh).inv ≫ (braiding fg_h h_fg).hom ≫
        (associator hf hf_g fg h_fg).inv =
      map f_gh f_hg (𝟙 F) (braiding gh hg).hom ≫ (associator fh fh_g hg f_hg).inv ≫
        map fh_g hf_g (braiding fh hf).hom (𝟙 G) :=
  hom_ext_right gh f_gh fun X Y Z f g h => by
    rw [ap_comp, ap_associator_inv, ap_res, ap_comp, ap_braiding, ap_res, ap_associator_inv, ap_comp,
      ap_map, ap_braiding, ap_id, tmul_res_right, ap_res, ap_comp, ap_associator_inv, ap_res, ap_map,
      ap_braiding, ap_id, tmul_res_left, ← res_comp, ← res_comp, ← res_comp, ← res_comp,
      Category.assoc, Category.assoc, BraidedCategory.hexagon_reverse]

end Published2.DayConvolution
