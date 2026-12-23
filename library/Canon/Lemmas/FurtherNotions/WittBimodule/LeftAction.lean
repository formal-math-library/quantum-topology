import Canon.HigherFusion.FusionTwo.Classification.CentralAction
import Canon.Lemmas.ShortProofs.HigherFusion.WittBimodule.Descent
import Canon.Lemmas.TensorCat.CentralizerFunctor

/-!
# The centralizer of the right action on a 1-morphism is the left action

Let `x` be a 1-morphism from `i` to `j` and `y` one back, such that `x ⊗ y` is a condensate of the
unit of `i` and the unit of `j` one of `y ⊗ x`.  Then the endomorphisms of the unit of `j` embed in
the Drinfeld centre of the endomorphisms of `x`, as the centralizer of those of the unit of `i`.

## Main results

* `FurtherNotions.WittBimodule.centralLeft_full`, `FurtherNotions.WittBimodule.centralLeft_faithful`: the
  embedding.
* `FurtherNotions.WittBimodule.essImage_centralLeft`: its image is the centralizer.
* `FurtherNotions.WittBimodule.essImage_comp_centralLeft`: the centralizer of both actions is the image
  of the transparent objects.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory MonoidalCategory HigherFusion LinearTwoCat TensorCat
open ShortProofs.HigherFusion.WittBimodule

namespace FurtherNotions.WittBimodule

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j : ι}

variable {x : D.hom i j} {y : D.hom j i}
  {p : D.tensor x y ⟶ D.unit i} {q : D.unit i ⟶ D.tensor x y}
  {η₀ : 𝟙 (D.tensor x y) ⟶ p ≫ q} {θ₀ : p ≫ q ⟶ 𝟙 (D.tensor x y)}
  {f : D.unit j ⟶ D.tensor y x} {g : D.tensor y x ⟶ D.unit j}
  {S₀ : 𝟙 (D.unit j) ⟶ f ≫ g} {R₀ : f ≫ g ⟶ 𝟙 (D.unit j)}

include S₀ R₀ in
/-- The left action is faithful when the unit is a condensate of `y ⊗ x`. -/
theorem centralLeft_faithful (h : S₀ ≫ R₀ = 𝟙 _) : (D.centralLeft x).Faithful where
  map_injective {b b' θ θ'} hθ := by
    have hθ' : (D.actLeft x).map θ = (D.actLeft x).map θ' :=
      congrArg (DrinfeldCenter.forget _).map hθ
    rw [← descend_map D h (x := x) θ, hθ', descend_map D h]

include η₀ θ₀ S₀ R₀ in
/-- The left action is full when moreover `x ⊗ y` is a condensate of the unit. -/
theorem centralLeft_full (hq : η₀ ≫ θ₀ = 𝟙 _) (h : S₀ ≫ R₀ = 𝟙 _) : (D.centralLeft x).Full where
  map_surjective {b b'} φ := by
    let η : (D.actLeft x).obj b ⟶ (D.actLeft x).obj b' := (DrinfeldCenter.forget _).map φ
    have hη : IsCentral D η := DrinfeldCenter.halfBraiding_comm φ
    exact ⟨descend D S₀ R₀ η, DrinfeldCenter.hom_ext (map_descend D η₀ θ₀ hq h hη)⟩

section Transport

variable {B : LinearTwoCat.{w, u} k}

/-- Squares that commute with transports agree up to transport. -/
theorem heq_of_squareComm {a b : B} {Za : a ⟶ a} {Zb : b ⟶ b} {x y : a ⟶ b} {e : x = y}
    {n : Za ≫ x ≅ x ≫ Zb} {m : Za ≫ y ≅ y ≫ Zb}
    (h : SquareComm n m (eqToHom e) (eqToHom e)) : HEq n.hom m.hom := by
  subst e
  exact heq_of_eq (by simpa [SquareComm] using h.symm)

/-- Pastings of squares that agree up to transport agree up to transport. -/
theorem pasteNat_heq {a b c : B} {Za : a ⟶ a} {Zb : b ⟶ b} {Zc : c ⟶ c} {x x' : a ⟶ b}
    {y y' : b ⟶ c} {n : Za ≫ x ≅ x ≫ Zb} {n' : Za ≫ x' ≅ x' ≫ Zb} {m : Zb ≫ y ≅ y ≫ Zc}
    {m' : Zb ≫ y' ≅ y' ≫ Zc} (hx : x = x') (hy : y = y') (hn : HEq n.hom n'.hom)
    (hm : HEq m.hom m'.hom) : HEq (pasteNat n m).hom (pasteNat n' m').hom := by
  subst hx hy
  obtain rfl := Iso.ext (eq_of_heq hn); obtain rfl := Iso.ext (eq_of_heq hm)
  rfl

/-- Squares that commute with 2-morphisms do so up to transport. -/
theorem squareComm_conj {a b : B} {Za : a ⟶ a} {Zb : b ⟶ b} {Za' : a ⟶ a} {Zb' : b ⟶ b}
    (ha : Za = Za') (hb : Zb = Zb') {x y x' y' : a ⟶ b} (hx : x = x') (hy : y = y')
    {n : Za ≫ x ≅ x ≫ Zb} {m : Za ≫ y ≅ y ≫ Zb} {n' : Za' ≫ x' ≅ x' ≫ Zb'}
    {m' : Za' ≫ y' ≅ y' ≫ Zb'} (hn : HEq n.hom n'.hom) (hm : HEq m.hom m'.hom) {θ : x ⟶ y}
    {θ' : x' ⟶ y'} (hθ : HEq θ θ') (h : SquareComm n m θ θ) : SquareComm n' m' θ' θ' := by
  subst ha hb hx hy
  obtain rfl := Iso.ext (eq_of_heq hn); obtain rfl := Iso.ext (eq_of_heq hm)
  obtain rfl := eq_of_heq hθ
  exact h

end Transport

include η₀ θ₀ in
/-- An endomorphism with a half-braiding that centralizes the right action is, with its
half-braiding, a value of the left action. -/
private theorem exists_iso_actLeft [IsIdempotentComplete (D.EndUnit j)] (hq : η₀ ≫ θ₀ = 𝟙 _)
    (h : S₀ ≫ R₀ = 𝟙 _) (v : x ⟶ x) (H : HalfBraid ((familyRight D x y v).endo false))
    (hH : ∀ a, H.iso (((alongRight D x y).map false false).obj a) =
      (familyRight D x y v).iso (s := false) (t := false) a) :
    ∃ (b : D.EndUnit j) (φ : (familyRight D x y v).endo false ≅ (D.actLeft x).obj b),
      ∀ c, LegsComm (H.iso c) (D.swapLeft b c) φ.hom φ.hom := by
  let PR := alongRight D x y
  let PL := alongLeft D x y
  let Φ := familyRight D x y v
  let M := Φ.retract H hH (s₀ := false) (t := true) η₀ θ₀ hq
  let F : x ⟶ M.pt := (PL.map false true).obj f
  let G : M.pt ⟶ x := (PL.map true false).obj g
  let S : 𝟙 x ⟶ F ≫ G := PL.mapUnit (s := false) (t := true) S₀
  let R : F ≫ G ⟶ 𝟙 x := PL.mapCounit (s := false) (t := true) R₀
  have hS : S ≫ R = 𝟙 _ := PL.mapUnit_mapCounit h
  let w₀ : D.tensor y x ⟶ D.tensor y x := ((D.left y).map x x).obj v
  let b₀ : D.EndUnit j := (f ≫ w₀) ≫ g
  have hW : (PL.map true true).obj w₀ = M.endo := by
    refine eq_of_heq (HEq.trans (castHom_obj_heq (two_left D x y true) (two_left D x y true)
      (((D.left x).map _ _).obj w₀)) (HEq.trans ?_ (castEnd_obj_heq _ _).symm))
    exact heq_obj (D.tensor_assoc x y x).symm (D.tensor_assoc x y x).symm
      (D.left_tensor x y x x) v
  have hT : (D.actLeft x).obj b₀ = (F ≫ M.endo) ≫ G := by
    rw [← congrArg (fun F => F.obj b₀) (alongLeft_map D x y), ← hW]
    exact ((PL.map_comp (s := false) (t := true) (r := false) (f ≫ w₀) g).trans
      (congrArg (· ≫ G) (PL.map_comp (s := false) (t := true) (r := true) f w₀)))
  let forth' : Φ.endo false ⟶ (D.actLeft x).obj b₀ := forth M F G S ≫ eqToHom hT.symm
  let back' : (D.actLeft x).obj b₀ ⟶ Φ.endo false := eqToHom hT ≫ back M F G R
  have hfb : forth' ≫ back' = 𝟙 _ := by
    simpa [forth', back'] using forth_back (H := H) hS
  -- both commute with the exchanges
  have hcomm : ∀ c : x ⟶ x,
      SquareComm (H.iso c).symm (D.swapLeft b₀ c).symm forth' forth' ∧
        SquareComm (D.swapLeft b₀ c).symm (H.iso c).symm back' back' := fun c₁ => by
    obtain ⟨c, rfl⟩ : ∃ c, (familyLeft D x y c).endo false = c₁ :=
      ⟨c₁, familyLeft_endo D x y c₁⟩
    let Ψ := familyLeft D x y c
    let P : Passage H M F G S R (Ψ.endo false) (Ψ.endo true) :=
      ⟨Ψ.iso (s := false) (t := true) f, Ψ.iso (s := true) (t := false) g,
        Ψ.squareComm_mapUnit (s := false) (t := true) S₀,
        Ψ.squareComm_mapCounit (s := false) (t := true) R₀⟩
    let a₀ : D.tensor x y ⟶ D.tensor x y := ((D.right y).map x x).obj c
    have hC : Ψ.endo true = (PR.map true true).obj a₀ := by
      refine eq_of_heq ((castEnd_obj_heq (two_left D x y true)
        (((D.right (D.tensor y x)).map x x).obj c)).trans (HEq.trans ?_
        (castHom_obj_heq (two_right D x y true) (two_right D x y true)
          (((D.right x).map _ _).obj a₀)).symm))
      exact (heq_obj (D.tensor_assoc x y x) (D.tensor_assoc x y x)
        (D.right_tensor y x x x) c).symm
    have hx : HEq (Retract.exchange M M (Ψ.endo true)).symm.hom
        (Ψ.iso (s := true) (t := true) w₀).hom := by
      refine (congr_arg_heq (fun C => (Retract.exchange M M C).symm.hom) hC).trans ?_
      refine (heq_of_eq (congrArg (·.symm.hom)
        (Φ.exchange_retract H hH (s₀ := false) (t := true) η₀ θ₀ hq a₀))).trans ?_
      refine (castSquare_inv_heq _ _ _ _).trans (HEq.trans ?_ (castSquare_hom_heq _ _ _ _).symm)
      exact D.middle_interchange y c v
    have hsq : HEq P.square.hom (Ψ.iso (s := false) (t := false) b₀).hom := by
      have h₁ := heq_of_squareComm (Ψ.comp (s := false) (t := true) (r := true) f w₀)
      have h₂ := heq_of_squareComm (Ψ.comp (s := false) (t := true) (r := false) (f ≫ w₀) g)
      have hfw : F ≫ M.endo = (PL.map false true).obj (f ≫ w₀) :=
        ((PL.map_comp (s := false) (t := true) (r := true) f w₀).trans
          (congrArg (F ≫ ·) hW)).symm
      refine (pasteNat_heq hfw rfl ?_ HEq.rfl).trans h₂.symm
      exact (pasteNat_heq rfl hW.symm HEq.rfl hx).trans h₁.symm
    have hswap : HEq (Ψ.iso (s := false) (t := false) b₀).hom
        (D.swapLeft b₀ (Ψ.endo false)).symm.hom := by
      refine (castSquare_hom_heq _ _ _ _).trans (HEq.trans ?_
        (castSquare_inv_heq _ _ _ _).symm)
      exact D.interchange_heq rfl rfl rfl rfl (heq_of_eq (familyLeft_endo D x y c).symm) HEq.rfl
    constructor
    · refine squareComm_conj rfl rfl rfl hT.symm HEq.rfl (hsq.trans hswap) ?_ P.forth_comm
      exact (comp_eqToHom_heq _ _).symm
    · refine squareComm_conj rfl rfl hT.symm rfl (hsq.trans hswap) HEq.rfl ?_ P.back_comm
      exact (eqToHom_comp_heq _ _).symm
  have hc : IsCentral D (back' ≫ forth') := fun c => by
    simpa using legsComm_symm ((hcomm c).2.comp (hcomm c).1)
  -- the idempotent descends and splits
  let e := descend D S₀ R₀ (back' ≫ forth')
  have he : (D.actLeft x).map e = back' ≫ forth' := map_descend D η₀ θ₀ hq h hc
  have hinj : ∀ {d d' : D.EndUnit j} {θ θ' : d ⟶ d'},
      (D.actLeft x).map θ = (D.actLeft x).map θ' → θ = θ' := fun {d d' θ θ'} hθ => by
    rw [← descend_map D h (x := x) θ, hθ, descend_map D h]
  have hee : e ≫ e = e := hinj (by
    rw [Functor.map_comp, he]
    simp [reassoc_of% hfb])
  obtain ⟨b, incl, proj, hip, hpi⟩ := IsIdempotentComplete.idempotents_split b₀ e hee
  let φ : Φ.endo false ≅ (D.actLeft x).obj b :=
    { hom := forth' ≫ (D.actLeft x).map proj
      inv := (D.actLeft x).map incl ≫ back'
      hom_inv_id := by
        rw [Category.assoc, ← Functor.map_comp_assoc, hpi, he]
        simp [hfb]
      inv_hom_id := by
        rw [Category.assoc, ← reassoc_of% he, ← Functor.map_comp, ← Functor.map_comp, ← hpi]
        simp [hip] }
  exact ⟨b, φ, fun c => by
    simpa using legsComm_symm ((hcomm c).1.comp
      (SquareComm.of_legsComm (legsComm_swapLeft D proj c)))⟩

/-- The half-braiding of an object of the centre. -/
private def halfBraid (Z : DrinfeldCenter (x ⟶ x)) :
    HalfBraid (B := D.hom i j) (x := x) ((DrinfeldCenter.forget _).obj Z) where
  iso := DrinfeldCenter.halfBraiding Z
  natural η := DrinfeldCenter.halfBraiding_naturality Z η
  comp f f' := Iso.ext (DrinfeldCenter.halfBraiding_tensor Z f f').symm

include η₀ θ₀ S₀ R₀ in
/-- **The centralizer of the right action is the left action.** -/
theorem essImage_centralLeft [IsIdempotentComplete (D.EndUnit j)] (hq : η₀ ≫ θ₀ = 𝟙 _)
    (h : S₀ ≫ R₀ = 𝟙 _) :
    (D.centralLeft x).essImage = centralizer (D.centralRight x).essImage := by
  have key (z : x ⟶ x) (H : HalfBraid z)
      (hR : ∀ a, H.iso ((D.actRight x).obj a) = (D.swapRight a z).symm) :
      ∃ (b : D.EndUnit j) (φ : z ≅ (D.actLeft x).obj b),
        ∀ c, LegsComm (H.iso c) (D.swapLeft b c) φ.hom φ.hom := by
    obtain ⟨v, rfl⟩ : ∃ v, (familyRight D x y v).endo false = z := ⟨z, familyRight_endo D x y z⟩
    refine exists_iso_actLeft D hq h v H fun a => ?_
    have ha : ((alongRight D x y).map false false).obj a = (D.actRight x).obj a :=
      congrArg (fun F => F.obj a) (alongRight_map D x y)
    refine Iso.ext (eq_of_heq (((congr_arg_heq (fun F => (H.iso F).hom) ha).trans
      (heq_of_eq (congrArg Iso.hom (hR a)))).trans ?_))
    refine (castSquare_inv_heq _ _ _ _).trans (HEq.trans ?_ (castSquare_hom_heq _ _ _ _).symm)
    exact interchange_inv_heq D rfl rfl rfl rfl HEq.rfl (heq_of_eq (familyRight_endo D x y v))
  ext Z
  constructor
  · rintro ⟨b, ⟨e⟩⟩ Y ⟨a, ⟨e'⟩⟩
    exact ((D.centralize_centralLeft_centralRight x b a).of_iso_left e).of_iso_right e'
  · intro hZ
    obtain ⟨b, φ, hφ⟩ := key _ (halfBraid D Z) fun a => by
      have hc := congrArg (DrinfeldCenter.forget _).map (hZ _ ⟨a, ⟨Iso.refl _⟩⟩)
      exact Iso.ext ((Iso.comp_hom_eq_id _).1 hc)
    let ψ : Z ⟶ (D.centralLeft x).obj b := DrinfeldCenter.homMk φ.hom hφ
    have : IsIso ((DrinfeldCenter.forget _).map ψ) := φ.isIso_hom
    have := isIso_of_reflects_iso ψ (DrinfeldCenter.forget _)
    exact ⟨b, ⟨(asIso ψ).symm⟩⟩

include η₀ θ₀ S₀ R₀ in
/-- **The centralizer of both actions consists of the values at transparent objects.** -/
theorem essImage_comp_centralLeft [IsIdempotentComplete (D.EndUnit j)] (hq : η₀ ≫ θ₀ = 𝟙 _)
    (h : S₀ ≫ R₀ = 𝟙 _) {E : Type u₁} [Category.{v₁} E] (J : E ⥤ D.EndUnit j)
    (hJ : J.essImage = mugerCenter (D.EndUnit j)) :
    (J ⋙ D.centralLeft x).essImage =
      centralizer ((D.centralLeft x).essImage ⊔ (D.centralRight x).essImage) := by
  have := centralLeft_faithful D (x := x) h
  ext Z
  constructor
  · rintro ⟨e, ⟨φ⟩⟩ Y hY
    refine Centralize.of_iso_left φ ?_
    rcases hY with ⟨b, ⟨ψ⟩⟩ | ⟨a, ⟨ψ⟩⟩
    · have he : mugerCenter (D.EndUnit j) (J.obj e) := hJ ▸ J.obj_mem_essImage e
      exact ((he b trivial).map (D.centralLeft x)).of_iso_right ψ
    · exact (D.centralize_centralLeft_centralRight x _ a).of_iso_right ψ
  · intro hZ
    obtain ⟨b, ⟨φ⟩⟩ : (D.centralLeft x).essImage Z := by
      rw [essImage_centralLeft D hq h]
      exact fun Y hY => hZ Y (Or.inr hY)
    obtain ⟨e, ⟨ψ⟩⟩ : J.essImage b := by
      rw [hJ]
      exact fun a _ => Centralize.of_map (D.centralLeft x)
        ((hZ _ (Or.inl ⟨a, ⟨Iso.refl _⟩⟩)).of_iso_left φ.symm)
    exact ⟨e, ⟨(D.centralLeft x).mapIso ψ ≪≫ φ⟩⟩

end FurtherNotions.WittBimodule
