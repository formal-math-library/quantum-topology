/-
Half-braidings on objects of 2Vect are exchanges of summands.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectSelfCentre
import Mathlib.Tactic.LinearCombination

/-!
# The objects of the Drinfeld centre of `2Vect`

With a single degree, every half-braiding of an object is isomorphic to the exchange of summands
by cells over the identity.
-/

universe u v

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k]

/-! ### Ends of isomorphic 1-morphisms -/

section Ends

variable {G : Type v} {X Y : GradedTwoVect k G} {f g : X ⟶ Y}

/-- An isomorphism matches every basis vector with one of the same ends. -/
theorem exists_ends (e : f ≅ g) (b : f.basis) :
    ∃ c, g.src c = f.src b ∧ g.tgt c = f.tgt b := by
  by_contra h
  have h1 : (e.hom ≫ e.inv).mat b b = (1 : k) := by rw [e.hom_inv_id, id_mat, if_pos rfl]
  rw [comp_mat, Finset.sum_eq_zero fun c _ => ?_] at h1
  · exact zero_ne_one h1
  · rw [e.hom.mat_eq_zero b c fun he => h ⟨c, he.1.symm, he.2.symm⟩, zero_mul]

/-- Isomorphic 1-morphisms have one basis vector for each pair of ends together. -/
theorem ends_injective (e : f ≅ g) (hf : Function.Injective fun b => (f.src b, f.tgt b)) :
    Function.Injective fun c => (g.src c, g.tgt c) := by
  have key : ∀ c, ∃ b, e.inv.mat c b ≠ 0 ∧ e.hom.mat b c ≠ 0 := fun c => by
    by_contra h
    have h1 : (e.inv ≫ e.hom).mat c c = (1 : k) := by rw [e.inv_hom_id, id_mat, if_pos rfl]
    rw [comp_mat, Finset.sum_eq_zero fun b _ => ?_] at h1
    · exact zero_ne_one h1
    · by_contra hne
      exact h ⟨b, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩
  intro c d hcd
  by_contra hne
  obtain ⟨b, hb, -⟩ := key c
  obtain ⟨b', -, hb'⟩ := key d
  obtain ⟨hb₁, hb₂⟩ := e.inv.ends hb
  obtain ⟨hb'₁, hb'₂⟩ := e.hom.ends hb'
  have hbb' : b' = b := hf (Prod.ext
    ((hb'₁.trans (congrArg Prod.fst hcd).symm).trans hb₁)
    ((hb'₂.trans (congrArg Prod.snd hcd).symm).trans hb₂))
  have h0 : (e.inv ≫ e.hom).mat c d = (0 : k) := by rw [e.inv_hom_id, id_mat, if_neg hne]
  rw [comp_mat, Finset.sum_eq_single b (fun b₂ _ hb₂' => ?_) (by simp)] at h0
  · exact mul_ne_zero hb (hbb' ▸ hb') h0
  · by_contra hne'
    obtain ⟨h₁, h₂⟩ := e.inv.ends (left_ne_zero_of_mul hne')
    exact hb₂' (hf (Prod.ext (h₁.symm.trans hb₁) (h₂.symm.trans hb₂)))

/-- A 1-morphism isomorphic to an identity has one basis vector at each summand, none between
two different ones. -/
theorem ends_of_iso_id {P : X ⟶ X} (e : 𝟙 X ≅ P) :
    (∀ p, P.src p = P.tgt p) ∧ Function.Bijective P.src := by
  have hd : ∀ p, P.src p = P.tgt p := fun p => by
    obtain ⟨x, hx₁, hx₂⟩ := exists_ends e.symm p
    exact hx₁.symm.trans hx₂
  refine ⟨hd, fun p q h => ends_injective e (fun _ _ h => congrArg Prod.fst h)
      (Prod.ext h ((hd p).symm.trans (h.trans (hd q)))), fun x => ?_⟩
  obtain ⟨p, hp, -⟩ := exists_ends e x
  exact ⟨p, hp⟩

/-- An equivalence has one basis vector at each summand of either end. -/
theorem bijective_of_equivalence (e : Bicategory.Equivalence X Y) :
    Function.Bijective e.hom.src ∧ Function.Bijective e.hom.tgt := by
  obtain ⟨hd, hi, hs⟩ := ends_of_iso_id e.unit
  obtain ⟨hd', hi', hs'⟩ := ends_of_iso_id e.counit.symm
  have ex : ∀ φ : e.hom.basis, ∃ ψ : e.inv.basis, e.hom.tgt φ = e.inv.src ψ := fun φ => by
    obtain ⟨p, hp⟩ := hs' (e.hom.tgt φ)
    exact ⟨p.fst, hp.symm⟩
  refine ⟨⟨fun φ φ' h => ?_, fun x => ?_⟩, ⟨fun φ φ' h => ?_, fun y => ?_⟩⟩
  · obtain ⟨ψ, hψ⟩ := ex φ
    obtain ⟨ψ', hψ'⟩ := ex φ'
    exact congrArg Meet.fst (hi (a₁ := Meet.mk φ ψ hψ) (a₂ := Meet.mk φ' ψ' hψ') h)
  · obtain ⟨p, hp⟩ := hs x
    exact ⟨p.fst, hp⟩
  · obtain ⟨ψ, hψ⟩ := ex φ
    refine congrArg Meet.fst (hi (a₁ := Meet.mk φ ψ hψ) (a₂ := Meet.mk φ' ψ (h.symm.trans hψ)) ?_)
    exact (hd (Meet.mk φ ψ hψ)).trans (hd (Meet.mk φ' ψ (h.symm.trans hψ))).symm
  · obtain ⟨p, hp⟩ := hs' y
    exact ⟨p.snd, ((hd' p).symm.trans hp)⟩

end Ends

/-! ### The components of a half-braiding -/

variable {G : Type v} [CommGroup G]

/-- The 1-morphism from one summand to another. -/
def edge [Subsingleton G] {x x' : GradedTwoVect k G} (z : x.ι) (w : x'.ι) : x ⟶ x' :=
  ⟨Unit, fun _ => z, fun _ => w, fun _ => Subsingleton.elim _ _⟩

variable {a : GradedTwoVect k G} (h : TwoHalfBraiding (untwisted k G) a)

/-- A component of the half-braiding, over the associator of `2Vect`. -/
def appHom (x : GradedTwoVect k G) :
    (tensorAssociator k G).tensorObj a x ⟶ (tensorAssociator k G).tensorObj x a :=
  h.app x

/-- A square of the half-braiding, over the associator of `2Vect`. -/
def appSquare {x x' : GradedTwoVect k G} (g : x ⟶ x') :
    (tensorAssociator k G).tensorHom (𝟙 a) g ≫ appHom h x' ≅
      appHom h x ≫ (tensorAssociator k G).tensorHom g (𝟙 a) :=
  h.squares g

/-- A monoidality cell of the half-braiding, over the associator of `2Vect`. -/
def appMon (x y : GradedTwoVect k G) :
    MonoidalityCell (tensorAssociator k G) (appHom h) x y :=
  h.monoidality x y

theorem bijective_app (x : GradedTwoVect k G) :
    Function.Bijective (appHom h x).src ∧ Function.Bijective (appHom h x).tgt := by
  obtain ⟨e, he⟩ := h.isEquivalence x
  change Function.Bijective (h.braid.app x).src ∧ Function.Bijective (h.braid.app x).tgt
  rw [← he]
  exact bijective_of_equivalence e

/-- The basis of a component, read off the summands it starts at. -/
def appEquiv (x : GradedTwoVect k G) : (appHom h x).basis ≃ a.ι × x.ι :=
  Equiv.ofBijective (appHom h x).src (bijective_app h x).1

theorem src_appEquiv_symm (x : GradedTwoVect k G) (p : a.ι × x.ι) :
    (appHom h x).src ((appEquiv h x).symm p) = p :=
  (appEquiv h x).apply_symm_apply p

/-- The summand of `a` at which the component at the unit ends. -/
def unitTgt (i : a.ι) : a.ι :=
  ((appHom h (unitObj k G)).tgt ((appEquiv h _).symm (i, ()))).2

variable [Subsingleton G]

/-- At every summand a component exchanges the factors, up to the component at the unit. -/
theorem app_tgt_aux (x : GradedTwoVect k G) (p : (appHom h x).basis) :
    (appHom h x).tgt p = (((appHom h x).src p).2, unitTgt h ((appHom h x).src p).1) := by
  obtain ⟨c, hc₁, hc₂⟩ := exists_ends
    (appSquare h (edge (x := unitObj k G) () ((appHom h x).src p).2))
    (Meet.mk (((appHom h x).src p).1, ()) p rfl)
  have hc : c.fst = (appEquiv h _).symm (((appHom h x).src p).1, ()) :=
    (appEquiv h _).eq_symm_apply.2 hc₁
  refine hc₂.symm.trans (Prod.ext rfl ?_)
  change c.snd.2 = _
  exact (congrArg Prod.snd c.meet).symm.trans
    (congrArg (fun w => ((appHom h (unitObj k G)).tgt w).2) hc)

theorem unitTgt_eq (i : a.ι) : unitTgt h i = i := by
  let o := unitObj k G
  let oo := (tensorAssociator k G).tensorObj o o
  obtain ⟨c, hc₁, hc₂⟩ := exists_ends (appMon h o o)
    (Meet.mk ((i, ()), ()) (Meet.mk ((appEquiv h oo).symm (i, ((), ())))
      ((appHom h oo).tgt ((appEquiv h oo).symm (i, ((), ())))) rfl)
      (src_appEquiv_symm h oo (i, ((), ()))).symm)
  have hR : unitTgt h i =
      (((appHom h oo).tgt ((appEquiv h oo).symm (i, ((), ())))).2) := by
    rw [app_tgt_aux h oo, src_appEquiv_symm]
  have hx : ((appHom h o).src c.fst.1).1 = i := congrArg (fun z => z.1.1) hc₁
  have hy : ((appHom h o).src c.snd.snd.2).1 = unitTgt h i := by
    have h₁ := congrArg (fun z => z.1.2) c.meet
    have h₂ := congrArg (fun z => z.2.1) c.snd.meet
    refine h₂.symm.trans (h₁.symm.trans ?_)
    change ((appHom h o).tgt c.fst.1).2 = _
    rw [app_tgt_aux h o, hx]
  have hinj : Function.Injective (unitTgt h) := fun i j hij => by
    have := (bijective_app h o).2.1
      (show (appHom h o).tgt ((appEquiv h o).symm (i, ())) =
          (appHom h o).tgt ((appEquiv h o).symm (j, ())) from Prod.ext rfl hij)
    exact congrArg Prod.fst ((appEquiv h o).symm.injective this)
  refine (hinj (?_ : unitTgt h (unitTgt h i) = unitTgt h i))
  refine Eq.trans ?_ ((congrArg (fun z => z.2.2) hc₂).trans hR.symm)
  change _ = ((appHom h o).tgt c.snd.snd.2).2
  rw [app_tgt_aux h o, hy]

theorem app_tgt (x : GradedTwoVect k G) (p : (appHom h x).basis) :
    (appHom h x).tgt p = (((appHom h x).src p).2, ((appHom h x).src p).1) := by
  rw [app_tgt_aux h x p, unitTgt_eq]

theorem tgt_appEquiv_symm (x : GradedTwoVect k G) (p : a.ι × x.ι) :
    (appHom h x).tgt ((appEquiv h x).symm p) = (p.2, p.1) :=
  (app_tgt h x _).trans (congrArg (fun q : a.ι × x.ι => (q.2, q.1)) (src_appEquiv_symm h x p))

/-! ### The squares of a half-braiding -/

variable {x x' : GradedTwoVect k G}

/-- The bases of the two sides of a square of a half-braiding. -/
def appSquareEquiv (g : x ⟶ x') :
    ((tensorAssociator k G).tensorHom (𝟙 a) g ≫ appHom h x').basis ≃
      (appHom h x ≫ (tensorAssociator k G).tensorHom g (𝟙 a)).basis where
  toFun p := Meet.mk ((appEquiv h x).symm (p.fst.1, g.src p.fst.2)) (p.fst.2, p.fst.1) (by
    rw [app_tgt, src_appEquiv_symm]; rfl)
  invFun q := Meet.mk (q.snd.2, q.snd.1) ((appEquiv h x').symm (q.snd.2, g.tgt q.snd.1))
    (src_appEquiv_symm h x' _).symm
  left_inv p := Meet.ext rfl ((appEquiv h x').symm_apply_eq.2 p.meet)
  right_inv q := Meet.ext ((appEquiv h x).symm_apply_eq.2 (by
      have hm := q.meet
      rw [app_tgt h] at hm
      exact Prod.ext (congrArg Prod.snd hm).symm (congrArg Prod.fst hm).symm)) rfl

theorem appSquareEquiv_src (g : x ⟶ x') : ∀ p,
    (appHom h x ≫ (tensorAssociator k G).tensorHom g (𝟙 a)).src (appSquareEquiv h g p) =
      ((tensorAssociator k G).tensorHom (𝟙 a) g ≫ appHom h x').src p :=
  fun _ => src_appEquiv_symm h x _

theorem appSquareEquiv_tgt (g : x ⟶ x') : ∀ p,
    (appHom h x ≫ (tensorAssociator k G).tensorHom g (𝟙 a)).tgt (appSquareEquiv h g p) =
      ((tensorAssociator k G).tensorHom (𝟙 a) g ≫ appHom h x').tgt p := fun p => by
  change _ = (appHom h x').tgt p.snd
  rw [app_tgt, ← p.meet]
  rfl

/-- The scalar of the square over an elementary 1-morphism. -/
def squareScalar (i : a.ι) (z : x.ι) (w : x'.ι) : k :=
  (appSquare h (edge z w)).hom.mat
    (Meet.mk (i, ()) ((appEquiv h x').symm (i, w)) (src_appEquiv_symm h x' (i, w)).symm)
    (appSquareEquiv h (edge z w)
      (Meet.mk (i, ()) ((appEquiv h x').symm (i, w)) (src_appEquiv_symm h x' (i, w)).symm))

theorem squares_eq (g : x ⟶ x') :
    (appSquare h g).hom = monoHom (appSquareEquiv h g)
      (fun p => squareScalar h p.fst.1 (g.src p.fst.2) (g.tgt p.fst.2))
      (appSquareEquiv_src h g) (appSquareEquiv_tgt h g) := by
  ext p q
  let z := g.src p.fst.2
  let w := g.tgt p.fst.2
  let η : edge z w ⟶ g := ⟨fun _ φ => if φ = p.fst.2 then 1 else 0,
    fun _ φ hne => if_neg fun e => hne (by subst e; exact ⟨rfl, rfl⟩)⟩
  let p₀ : ((tensorAssociator k G).tensorHom (𝟙 a) (edge z w) ≫ appHom h x').basis :=
    Meet.mk (p.fst.1, ()) ((appEquiv h x').symm (p.fst.1, w))
      (src_appEquiv_symm h x' (p.fst.1, w)).symm
  have hN : leftMap₂ (S := tensorAssociator k G) a η ▷ appHom h x' ≫ (appSquare h g).hom =
      (appSquare h (edge z w)).hom ≫ appHom h x ◁ rightMap₂ (S := tensorAssociator k G) η a :=
    h.braid.naturality_naturality η
  have hsnd : p.snd = (appEquiv h x').symm (p.fst.1, w) :=
    (appEquiv h x').eq_symm_apply.2 p.meet.symm
  have h0 := congrArg (fun m => Hom₂.mat m p₀ q) hN
  simp only [comp_mat] at h0
  rw [Finset.sum_eq_single p, Finset.sum_eq_single (appSquareEquiv h (edge z w) p₀)] at h0
  · rw [whiskerRight_mat, whiskerLeft_mat] at h0
    rw [if_pos (show p₀.snd = p.snd from hsnd.symm)] at h0
    change (Hom₂.mat (𝟙 (𝟙 a)) p.fst.1 p.fst.1 * η.mat () p.fst.2) * _ =
      _ * (if (appEquiv h x).symm (p.fst.1, z) = q.fst then
        η.mat () q.snd.1 * Hom₂.mat (𝟙 (𝟙 a)) p.fst.1 q.snd.2 else 0) at h0
    simp only [η, Hom₂.mat_mk, if_true, id_mat, one_mul] at h0
    rw [h0]
    change _ = ite (appSquareEquiv h g p = q) _ _
    by_cases he : appSquareEquiv h g p = q
    · subst he
      simp [squareScalar, appSquareEquiv, p₀, z, w]
    · rw [if_neg he]
      split_ifs with h₁ h₂ h₃
      · exact absurd (Meet.ext h₁ (Prod.ext h₂.symm h₃)) he
      all_goals simp
  · intro s _ hs
    by_contra hne
    obtain ⟨h₁, -⟩ := (appSquare h (edge z w)).hom.ends (left_ne_zero_of_mul hne)
    refine hs (Meet.ext ((appEquiv h x).eq_symm_apply.2 h₁.symm) (Prod.ext rfl ?_))
    have hm := congrArg Prod.snd s.meet
    rw [app_tgt h] at hm
    exact hm.symm.trans (congrArg Prod.fst h₁).symm
  · simp
  · intro r _ hr
    rw [whiskerRight_mat]
    split_ifs with hr'
    · change (Hom₂.mat (𝟙 (𝟙 a)) p.fst.1 r.fst.1 * η.mat () r.fst.2) * _ = 0
      simp only [η, Hom₂.mat_mk, id_mat]
      split_ifs with h₁ h₂
      · exact absurd (Meet.ext (Prod.ext h₁.symm h₂) (hr'.symm.trans hsnd.symm)) hr
      all_goals simp
    · simp
  · simp

/-! ### The monoidality cells -/

variable (x) (y : GradedTwoVect k G)

/-- The source of a monoidality cell. -/
abbrev monSource :=
  (tensorAssociator k G).assocApp a x y ≫ appHom h ((tensorAssociator k G).tensorObj x y) ≫
    (tensorAssociator k G).assocApp x y a

/-- The target of a monoidality cell. -/
abbrev monTarget :=
  (tensorAssociator k G).tensorHom (appHom h x) (𝟙 y) ≫ (tensorAssociator k G).assocApp x a y ≫
    (tensorAssociator k G).tensorHom (𝟙 x) (appHom h y)

omit [Subsingleton G] in
theorem injective_monSource : Function.Injective (monSource h x y).src :=
  injective_src_comp Function.injective_id
    (injective_src_comp (bijective_app h _).1.1 Function.injective_id)

omit [Subsingleton G] in
theorem injective_monTarget : Function.Injective (monTarget h x y).src :=
  injective_src_comp (injective_src_tensorHom (bijective_app h x).1.1 Function.injective_id)
    (injective_src_comp Function.injective_id
      (injective_src_tensorHom Function.injective_id (bijective_app h y).1.1))

/-- The bases of the two sides of a monoidality cell. -/
def monEquiv : (monSource h x y).basis ≃ (monTarget h x y).basis where
  toFun p := Meet.mk ((appEquiv h x).symm p.fst.1, p.fst.2)
    (Meet.mk ((p.fst.1.2, p.fst.1.1), p.fst.2) (p.fst.1.2, (appEquiv h y).symm (p.fst.1.1, p.fst.2))
      (Prod.ext rfl (src_appEquiv_symm h y (p.fst.1.1, p.fst.2)).symm))
    (Prod.ext (tgt_appEquiv_symm h x p.fst.1) rfl)
  invFun q := Meet.mk ((appHom h x).src q.fst.1, q.fst.2)
    (Meet.mk ((appEquiv h _).symm (((appHom h x).src q.fst.1).1, ((appHom h x).src q.fst.1).2,
      q.fst.2))
      ((((appHom h x).src q.fst.1).2, q.fst.2), ((appHom h x).src q.fst.1).1)
      (tgt_appEquiv_symm h _ _))
    (src_appEquiv_symm h _ _).symm
  left_inv _ := injective_monSource h x y (Prod.ext (src_appEquiv_symm h x _) rfl)
  right_inv q := injective_monTarget h x y
    (Prod.ext (congrArg (appHom h x).src ((appEquiv h x).symm_apply_apply q.fst.1)) rfl)

theorem monEquiv_src : ∀ p,
    (monTarget h x y).src (monEquiv h x y p) = (monSource h x y).src p :=
  fun _ => Prod.ext (src_appEquiv_symm h x _) rfl

theorem monEquiv_tgt : ∀ p,
    (monTarget h x y).tgt (monEquiv h x y p) = (monSource h x y).tgt p := fun p => by
  have h₂ : ((p.fst.1.2, p.fst.2), p.fst.1.1) = p.snd.snd :=
    ((congrArg (fun q : a.ι × (x.ι × y.ι) => (q.2, q.1)) p.meet).trans
      (app_tgt h _ p.snd.fst).symm).trans p.snd.meet
  exact (congrArg (Prod.mk p.fst.1.2) (tgt_appEquiv_symm h y (p.fst.1.1, p.fst.2))).trans
    (congrArg (Equiv.prodAssoc x.ι y.ι a.ι) h₂)

/-- The scalar of a monoidality cell. -/
def monScalar (q : (a.ι × x.ι) × y.ι) : k :=
  let p : (monSource h x y).basis :=
    Meet.mk q (Meet.mk ((appEquiv h _).symm (q.1.1, q.1.2, q.2)) ((q.1.2, q.2), q.1.1)
      (tgt_appEquiv_symm h _ _)) (src_appEquiv_symm h _ _).symm
  (appMon h x y).hom.mat p (monEquiv h x y p)

theorem monoidality_eq :
    (appMon h x y).hom = monoHom (f := monSource h x y) (g := monTarget h x y)
      (monEquiv h x y) (fun p => monScalar h x y p.fst) (monEquiv_src h x y)
      (monEquiv_tgt h x y) := by
  refine (eq_monoHom_of_injective (monEquiv h x y) (monEquiv_src h x y) (monEquiv_tgt h x y)
    (injective_monTarget h x y) _).trans (monoHom_congr (fun _ => rfl) fun p => ?_)
  conv_lhs => rw [injective_monSource h x y (a₁ := p)
    (a₂ := Meet.mk p.fst (Meet.mk ((appEquiv h _).symm (p.fst.1.1, p.fst.1.2, p.fst.2))
      ((p.fst.1.2, p.fst.2), p.fst.1.1) (tgt_appEquiv_symm h _ _))
      (src_appEquiv_symm h _ _).symm) rfl]
  rfl

theorem monScalar_ne_zero (q : (a.ι × x.ι) × y.ι) : monScalar h x y q ≠ 0 :=
  coeff_ne_zero (appMon h x y) (monoidality_eq h x y)
    (Meet.mk q (Meet.mk ((appEquiv h _).symm (q.1.1, q.1.2, q.2)) ((q.1.2, q.2), q.1.1)
      (tgt_appEquiv_symm h _ _)) (src_appEquiv_symm h _ _).symm)

/-! ### Relations between the scalars -/

variable {x}

theorem squareScalar_ne_zero (i : a.ι) (z : x.ι) (w : x'.ι) : squareScalar h i z w ≠ 0 := fun hc =>
  coeff_ne_zero (appSquare h (edge z w)) (squares_eq h (edge z w))
    (Meet.mk (i, ()) ((appEquiv h x').symm (i, w)) (src_appEquiv_symm h x' (i, w)).symm) hc

theorem squareScalar_self (i : a.ι) (z : x.ι) : squareScalar h i z z = 1 := by
  have hn : (appSquare h (𝟙 x)).hom ≫ appHom h x ◁
        (tensor₂ (𝟙 (𝟙 x)) (𝟙 (𝟙 a)) ≫ ((tensorAssociator k G).tensorIdIso x a).hom) =
      (tensor₂ (𝟙 (𝟙 a)) (𝟙 (𝟙 x)) ≫ ((tensorAssociator k G).tensorIdIso a x).hom) ▷ appHom h x ≫
        (λ_ (appHom h x)).hom ≫ (ρ_ (appHom h x)).inv :=
    h.braid.naturality_id x
  simp only [squares_eq, id_eq_monoHom, tensorIdIso_eq, monoIso_hom, monoIso_inv, leftUnitor_eq,
    rightUnitor_eq, whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom,
    monoHom_comp] at hn
  have := coeff_eq_of_monoHom_eq hn
    (Meet.mk (i, z) ((appEquiv h x).symm (i, z)) (src_appEquiv_symm h x (i, z)).symm)
    (by simp; exact squareScalar_ne_zero h i z z)
  simp at this
  exact this

theorem squareScalar_mul {x'' : GradedTwoVect k G} (i : a.ι) (z : x.ι) (w : x'.ι) (v : x''.ι) :
    squareScalar h i z w * squareScalar h i w v = squareScalar h i z v := by
  have hn : (appSquare h (edge z w ≫ edge w v)).hom ≫ appHom h x ◁
        (rightComp (S := tensorAssociator k G) (edge z w) (edge w v) a).hom =
      (leftComp (S := tensorAssociator k G) a (edge z w) (edge w v)).hom ▷ appHom h x'' ≫
        (α_ _ _ (appHom h x'')).hom ≫
        (tensorAssociator k G).tensorHom (𝟙 a) (edge z w) ◁ (appSquare h (edge w v)).hom ≫
        (α_ _ (appHom h x') _).inv ≫
        (appSquare h (edge z w)).hom ▷ (tensorAssociator k G).tensorHom (edge w v) (𝟙 a) ≫
        (α_ (appHom h x) _ _).hom :=
    h.braid.naturality_comp (edge z w) (edge w v)
  simp only [squares_eq, rightComp_eq, leftComp_eq, Iso.trans_hom, Iso.symm_hom, tensorHomIso_hom,
    Iso.refl_hom, id_eq_monoHom, tensorator_eq, monoIso_hom, monoIso_inv, associator_eq,
    leftUnitor_eq, whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp] at hn
  have := coeff_eq_of_monoHom_eq hn
    (Meet.mk (i, Meet.mk () () rfl) ((appEquiv h x'').symm (i, v))
      (src_appEquiv_symm h x'' (i, v)).symm)
    (by simp; exact squareScalar_ne_zero h i z v)
  simp at this
  exact ((mul_comm _ _).trans this.symm)

theorem monScalar_mul {y' : GradedTwoVect k G} (i : a.ι) (z : x.ι) (w : y.ι) (z' : x'.ι)
    (w' : y'.ι) :
    monScalar h x' y' ((i, z'), w') * (squareScalar h i z z' * squareScalar h i w w') =
      squareScalar h i (x := (tensorAssociator k G).tensorObj x y)
          (x' := (tensorAssociator k G).tensorObj x' y') (z, w) (z', w') *
        monScalar h x y ((i, z), w) := by
  have hn : (tensorAssociator k G).tensorHom ((tensorAssociator k G).tensorHom (𝟙 a) (edge z z'))
          (edge w w') ◁ (appMon h x' y').hom ≫
        (pasteNat ((tensorAssociator k G).tensorNat (appSquare h (edge z z')) (idNat (edge w w')))
          (pasteNat ((tensorAssociator k G).assocNat (edge z z') (𝟙 a) (edge w w'))
            ((tensorAssociator k G).tensorNat (idNat (edge z z'))
              (appSquare h (edge w w'))))).hom =
      (pasteNat ((tensorAssociator k G).assocNat (𝟙 a) (edge z z') (edge w w'))
          (pasteNat (appSquare h ((tensorAssociator k G).tensorHom (edge z z') (edge w w')))
            ((tensorAssociator k G).assocNat (edge z z') (edge w w') (𝟙 a)))).hom ≫
        (appMon h x y).hom ▷ (tensorAssociator k G).tensorHom (edge z z')
          ((tensorAssociator k G).tensorHom (edge w w') (𝟙 a)) :=
    h.monoidality_naturality (edge z z') (edge w w')
  simp only [squares_eq, monoidality_eq, pasteNat, TensorAssociator.tensorNat, idNat,
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, tensorHomIso_hom, tensorator_eq, assocNat_eq, monoIso_hom, monoIso_inv,
    associator_eq, leftUnitor_eq, rightUnitor_eq, whiskerLeft_monoHom, monoHom_whiskerRight,
    tensor₂_monoHom, monoHom_comp] at hn
  have := coeff_eq_of_monoHom_eq hn
    (Meet.mk ((i, ()), ())
      (Meet.mk ((i, z'), w') (Meet.mk ((appEquiv h _).symm (i, (z', w'))) ((z', w'), i)
        (tgt_appEquiv_symm h _ _)) (src_appEquiv_symm h _ _).symm) rfl)
    (by simp; exact ⟨monScalar_ne_zero h x' y' _,
      squareScalar_ne_zero h i _ _, squareScalar_ne_zero h i _ _⟩)
  simp at this
  exact this

/-! ### The cells over the identity -/

/-- The coefficient of the cell at the unit. -/
def unitCoeff (i : a.ι) : k :=
  squareScalar h i (x := unitObj k G)
      (x' := (tensorAssociator k G).tensorObj (unitObj k G) (unitObj k G)) () ((), ()) /
    monScalar h (unitObj k G) (unitObj k G) ((i, ()), ())

/-- The coefficient of the cell at a summand. -/
def cellCoeff (x : GradedTwoVect k G) (q : a.ι × x.ι) : k :=
  squareScalar h q.1 (x := unitObj k G) () q.2 * unitCoeff h q.1

theorem cellCoeff_ne_zero (q : a.ι × x.ι) : cellCoeff h x q ≠ 0 :=
  mul_ne_zero (squareScalar_ne_zero h _ _ _)
    (div_ne_zero (squareScalar_ne_zero h _ _ _) (monScalar_ne_zero h _ _ _))

theorem cellCoeff_mul (i : a.ι) (z : x.ι) (z' : x'.ι) :
    cellCoeff h x (i, z) * squareScalar h i z z' = cellCoeff h x' (i, z') := by
  rw [cellCoeff, cellCoeff, ← squareScalar_mul h i (x := unitObj k G) () z z']
  ring

theorem cellCoeff_tensor {y : GradedTwoVect k G} (i : a.ι) (z : x.ι) (w : y.ι) :
    monScalar h x y ((i, z), w) * (cellCoeff h x (i, z) * cellCoeff h y (i, w)) =
      cellCoeff h ((tensorAssociator k G).tensorObj x y) (i, (z, w)) := by
  have hm := monScalar_mul h (x := unitObj k G) (y := unitObj k G) (x' := x) (y' := y) i () () z w
  have hd := squareScalar_mul h i (x := unitObj k G)
    (x' := (tensorAssociator k G).tensorObj (unitObj k G) (unitObj k G))
    (x'' := (tensorAssociator k G).tensorObj x y) () ((), ()) (z, w)
  have hr := monScalar_ne_zero h (unitObj k G) (unitObj k G) ((i, ()), ())
  simp only [cellCoeff, unitCoeff]
  rw [← hd]
  field_simp
  linear_combination
    squareScalar h i (x := unitObj k G)
      (x' := (tensorAssociator k G).tensorObj (unitObj k G) (unitObj k G)) () ((), ()) ^ 2 * hm

/-- The bases of the two sides of a cell over the identity. -/
def cellEquiv (x : GradedTwoVect k G) :
    ((tensorAssociator k G).tensorHom (𝟙 a) (𝟙 x) ≫ appHom h x).basis ≃
      ((swapBraiding k G).bApp a x ≫ (tensorAssociator k G).tensorHom (𝟙 x) (𝟙 a)).basis where
  toFun p := Meet.mk p.fst (p.fst.2, p.fst.1) rfl
  invFun q := Meet.mk q.fst ((appEquiv h x).symm q.fst) (src_appEquiv_symm h x q.fst).symm
  left_inv p := Meet.ext rfl ((appEquiv h x).symm_apply_eq.2 p.meet)
  right_inv q := Meet.ext rfl q.meet

omit [Subsingleton G] in
theorem cellEquiv_src (x : GradedTwoVect k G) : ∀ p,
    ((swapBraiding k G).bApp a x ≫ (tensorAssociator k G).tensorHom (𝟙 x) (𝟙 a)).src
        (cellEquiv h x p) =
      ((tensorAssociator k G).tensorHom (𝟙 a) (𝟙 x) ≫ appHom h x).src p :=
  fun _ => rfl

theorem cellEquiv_tgt (x : GradedTwoVect k G) : ∀ p,
    ((swapBraiding k G).bApp a x ≫ (tensorAssociator k G).tensorHom (𝟙 x) (𝟙 a)).tgt
        (cellEquiv h x p) =
      ((tensorAssociator k G).tensorHom (𝟙 a) (𝟙 x) ≫ appHom h x).tgt p := fun p => by
  change _ = (appHom h x).tgt p.snd
  rw [app_tgt, ← p.meet]
  rfl

/-- The cells over the identity from the exchange of summands to a half-braiding. -/
def objCell : CellOver (tensorAssociator k G) (fun w => (swapBraiding k G).bApp a w) (appHom h)
    (𝟙 a) := fun x =>
  monoIso (cellEquiv h x) (fun p => Units.mk0 (cellCoeff h x p.fst) (cellCoeff_ne_zero h p.fst))
    (cellEquiv_src h x) (cellEquiv_tgt h x)

theorem objCell_hom (x : GradedTwoVect k G) : (objCell h x).hom =
    monoHom (cellEquiv h x) (fun p => cellCoeff h x p.fst) (cellEquiv_src h x)
      (cellEquiv_tgt h x) :=
  rfl

theorem objCell_natural :
    CellNatural (S := tensorAssociator k G) (fun g => (swapBraiding k G).bNat (𝟙 a) g)
      (fun g => appSquare h g) (objCell h) := by
  intro x x' g
  simp only [objCell_hom, squares_eq, pasteNat, TensorAssociator.tensorInterchange,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, tensorHomIso_hom, tensorHomIso_inv, tensorator_eq, bNat_eq, monoIso_hom,
    monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq, whiskerLeft_monoHom,
    monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
  refine monoHom_congr (fun p => ?_) (fun p => ?_)
  · refine Meet.ext (Meet.ext ?_ ?_) ?_
    all_goals obtain ⟨⟨⟨i, φ⟩, ⟨⟨i', z'⟩, r⟩, hr⟩, hm⟩ := p
    all_goals change (i, g.tgt φ) = (i', z') at hm
    all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
    all_goals rfl
  · simp
    have e' : g.tgt p.fst.2 = p.snd.fst.2 := congrArg Prod.snd p.meet
    refine Eq.trans ?_ ((cellCoeff_mul h p.snd.fst.1 (g.src p.fst.2) (g.tgt p.fst.2)).symm.trans
      (mul_comm _ _))
    rw [e']
    rfl

theorem objCell_monoidal :
    CellMonoidal (S := tensorAssociator k G) (fun x y => (hexagonators k G).hexR a x y)
      (appMon h) (objCell h) := by
  intro x y
  have hh : (hexagonators k G).hexR = fun A B C =>
      relabel (hexREquiv A B C) (hexREquiv_src A B C) (hexREquiv_tgt A B C) := rfl
  simp only [objCell_hom, monoidality_eq, hh, cellAtTensor, pasteNat, TensorAssociator.tensorNat,
    idNat, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, id_eq_monoHom, whiskerLeftIso_hom,
    whiskerRightIso_hom, tensorHomIso_hom, tensorIdIso_eq, tensorator_eq, assocNat_eq,
    monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq, whiskerLeft_monoHom,
    monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
  refine monoHom_congr_of_injective ?_ fun p => ?_
  · repeat' first
      | exact Function.injective_id
      | apply injective_src_tensorHom
      | apply injective_src_comp
  · obtain ⟨⟨q, ⟨q', r⟩, hr⟩, hm⟩ := p
    change q = q' at hm
    subst hm
    simp
    refine Eq.trans ?_ ((cellCoeff_tensor h q.1.1 q.1.2 q.2).trans ?_)
    · rfl
    · rfl

/-- Every half-braided object is equivalent to an object with the exchange of summands. -/
theorem exists_equivalence_swap :
    ∃ (b : GradedTwoVect k G)
      (f : TwoHalfBraiding.Hom ((swapCentral k G).halfBraiding b) h)
      (e : Bicategory.Equivalence ((swapCentral k G).obj b) a), e.hom = f.hom :=
  ⟨a, ⟨𝟙 a, objCell h, objCell_natural h, objCell_monoidal h⟩,
    Bicategory.Equivalence.id a, rfl⟩

end HigherFusion.GradedTwoVect

end
