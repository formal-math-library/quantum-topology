/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Elements
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Union.Weight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Action

/-!
# The colouring of an embedded graph

The colouring of an embedded graph is that of the larger one if the tracks go along and the
morphisms of the coupons agree, as morphisms of the upright graphs.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.Embedding.tracksAgree`: tracks go along if their classes do.
* `FurtherTheorems.GraphHQFT.CutGraph.Embedding.TracksAgree.colouringIso`: the isomorphism of the
  colourings.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.SurgeryHQFT
open FurtherProofs.HQFTComparison (boxMix)
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C) {ι ι' : Type}
  {V : ι → C} {V' : ι' → C} (e : ι → ι') (θ : ∀ a, V a ⟶ V' (e a))

/-- Morphisms of the strands of a row that is renamed by `e`, in the product of a family. -/
theorem exists_rowIso_rename : ∀ {m : ℕ} {Y Z : Fin m → C} {l : Fin m → G × ι}
    (f : ∀ i, Y i ≅ (S.action.F (l i).1).obj (V (l i).2))
    (f' : ∀ i, Z i ≅ (S.action.F (l i).1).obj (V' (e (l i).2))) (t : ∀ i, Y i ≅ Z i),
    (∀ i, (t i).hom ≫ (f' i).hom = (f i).hom ≫ (S.action.F (l i).1).map (θ (l i).2)) →
    ∃ E : rowObj S (fun a => V' (e a)) (List.ofFn l) =
        rowObj S V' (List.ofFn fun i => ((l i).1, e (l i).2)),
      (tensorIso (𝟭 C) rfl t).hom ≫ (rowIso S V' (l := fun i => ((l i).1, e (l i).2)) rfl f').hom =
        (rowIso S V rfl f).hom ≫ rowMap S (List.ofFn l) (fun _ => θ) ≫ eqToHom E
  | 0, _, _, _, _, _, _, _ => by
    refine ⟨rfl, ?_⟩
    change 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)
    simp
  | m + 1, Y, Z, l, f, f', t, H => by
    have key : ∀ {A B A' B' P Q P' Q' Q'' U U' U'' : C} {t : A ⟶ A'} {T : B ⟶ B'} {f' : A' ⟶ P'}
        {R' : B' ⟶ Q'} {f : A ⟶ P} {R : B ⟶ Q} {φ : P ⟶ P'} {M : Q ⟶ Q''} {N : U ⟶ U''}
        (hQ : Q'' = Q') (a : P' ⊗ Q' = U') (b : P ⊗ Q = U) (c : P' ⊗ Q'' = U''),
        t ≫ f' = f ≫ φ → T ≫ R' = R ≫ M ≫ eqToHom hQ →
          eqToHom b ≫ N = (φ ⊗ₘ M) ≫ eqToHom c →
          ∃ E : U'' = U', ((t ⊗ₘ T) ≫ 𝟙 (A' ⊗ B')) ≫ (f' ⊗ₘ R') ≫ eqToHom a =
            ((f ⊗ₘ R) ≫ eqToHom b) ≫ N ≫ eqToHom E := by
      rintro A B A' B' P Q P' Q' _ _ _ _ t T f' R' f R φ M N rfl rfl rfl rfl h₀ h₁ h₂
      obtain rfl : N = φ ⊗ₘ M := by simpa using h₂
      refine ⟨rfl, ?_⟩
      simp only [eqToHom_refl, Category.comp_id] at h₁ ⊢
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₀, h₁]
    obtain ⟨hE, ih⟩ := exists_rowIso_rename (fun i => f i.succ) (fun i => f' i.succ)
      (fun i => t i.succ) fun i => H i.succ
    exact key hE
      (congrArg (rowObj S V') (List.ofFn_succ (f := fun i => ((l i).1, e (l i).2)))).symm
      (congrArg (rowObj S V) List.ofFn_succ).symm
      (congrArg (rowObj S fun a => V' (e a)) List.ofFn_succ).symm (H 0) ih
      (eqToHom_rowMap S (V' := fun a => V' (e a)) (List.ofFn_succ (f := l)).symm fun _ => θ)

/-- Morphisms of the strands of a row that is renamed by `e`, for rows given separately. -/
theorem exists_rowIso_rename_of_eq {m n : ℕ} (h : m = n) {Y : Fin m → C} {Z : Fin n → C}
    {l : Fin m → G × ι} {l' : Fin n → G × ι'} (hl : ∀ i, l' (i.cast h) = ((l i).1, e (l i).2))
    (f : ∀ i, Y i ≅ (S.action.F (l i).1).obj (V (l i).2))
    (f' : ∀ i, Z i ≅ (S.action.F (l' i).1).obj (V' (l' i).2)) (t : ∀ i, Y i ≅ Z (i.cast h))
    (H : ∀ i, (t i).hom ≫ (f' (i.cast h)).hom = (f i).hom ≫ (S.action.F (l i).1).map (θ (l i).2) ≫
      eqToHom (congrArg (fun a => (S.action.F a.1).obj (V' a.2)) (hl i).symm)) :
    ∃ E : rowObj S (fun a => V' (e a)) (List.ofFn l) = rowObj S V' (List.ofFn l'),
      (tensorIso (𝟭 C) h t).hom ≫ (rowIso S V' rfl f').hom =
        (rowIso S V rfl f).hom ≫ rowMap S (List.ofFn l) (fun _ => θ) ≫ eqToHom E := by
  subst h
  obtain rfl : l' = fun i => ((l i).1, e (l i).2) := funext hl
  exact exists_rowIso_rename S e θ f f' t fun i => by simpa using H i

end FurtherTheory.GraphHQFT

open FurtherTheory.GraphHQFT

namespace FurtherTheorems.GraphHQFT.CutGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {V W : HQFT.Cobordism.{0} 2}
  {Γ : CutGraph V} {Δ : CutGraph W} {g : C(↥Γ.supportᶜ, X)} {g' : C(↥Δ.supportᶜ, X)}

/-- The strand at a place on a base of a coupon in the larger graph. -/
theorem Part.strand_legStrand (F : Part Γ Δ) (top : Bool) (a : Γ.Arc) :
    F.strand (Γ.legStrand top a) = Δ.legStrand top (F.slot a) := by
  cases top
  · exact F.strand_strand a false
  · refine (F.strand_strand (Γ.perm.symm a) true).trans (congrArg (Δ.strand · true) ?_)
    exact congrArg (fun a => Δ.perm.symm (F.slot a)) (Γ.perm.apply_symm_apply a)

namespace Embedding

variable {F : Embedding Γ Δ} {hs : ∀ v ∉ Γ.support, F.map v ∉ Δ.support}
  {hg : ∀ v, g' (F.offMap hs v) = g v} {u : Γ.Colouring S φ g} {u' : Δ.Colouring S φ g'}

/-- The line in a strand runs along its parallel copy. -/
theorem mk_strandLine {r : Γ.Strand} {t : I}
    (ht : F.map (Γ.strandBase r) = Δ.thick (F.strand r) (1 / 2, t, 1)) {y : X}
    (hy : ((Δ.uprightMap g').comp (Δ.toUpright.front (F.strand r))) t = y)
    (hy' : g' (F.offMap hs (Γ.strandBase r)) = y) :
    .mk (((F.strandLine hs r).map g'.continuous).cast hy'.symm rfl) =
      along ((Δ.uprightMap g').comp (Δ.toUpright.front (F.strand r))) (t := 1) hy rfl := by
  have h := (F.exists_map_thick r base_mem).choose_spec
  have e : (F.exists_map_thick r base_mem).choose = t := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
    ((Δ.toUpright.isThick_arc (F.strand r)).injOn_box (F.base_mem' r)
      ⟨by norm_num, t.2, by norm_num⟩ (h.2.symm.trans ht))
  refine mk_eq_of_liesAlong (κ := Δ.toUpright.front (F.strand r)) (straight t 1)
    (γ := fun s => Δ.thick (F.strand r) (1 / 2, t + s * (1 - t), 1)) (fun s => ?_)
      (fun u => front_straight _ _ _ u rfl) _ _
  have key : ((F.strandLine hs r s : ↥Δ.supportᶜ) : W.W) =
      Δ.thick (F.strand r) (1 / 2, t + s * (1 - t), 1) := by
    refine congrArg (Δ.thick (F.strand r)) ?_
    rw [e]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [boxMix, ← add_mul]
    · simp [boxMix]
      ring
    · simp [boxMix]
  have hm := (F.strandLine hs r s).2
  rw [key] at hm
  exact ⟨hm, congrArg g' (Subtype.ext key)⟩

/-- **Tracks go along** if their classes do: those of coupons are the same, and that of a strand is
led along the parallel copy of the larger strand. -/
theorem tracksAgree (hc : ∀ c, ∃ h, u'.toUpright.couponTrack (F.coupon c) =
      (u.toUpright.couponTrack c).cast rfl h)
    (hr : ∀ r, ∃ t hy, F.map (Γ.strandBase r) = Δ.thick (F.strand r) (1 / 2, (t : I), 1) ∧
      u'.toUpright.track (F.strand r) = (u.toUpright.track r).trans (along
        ((Δ.uprightMap g').comp (Δ.toUpright.front (F.strand r))) (s := t) (t := 1) hy rfl)) :
    F.TracksAgree hs hg u u' where
  coupon c := by
    obtain ⟨h, hc⟩ := hc c
    exact Path.Homotopic.Quotient.eq.1 hc
  strand r := by
    obtain rfl : g = g'.comp (F.offMap hs) := ContinuousMap.ext fun v => (hg v).symm
    obtain ⟨t, hy, ht, h⟩ := hr r
    exact Path.Homotopic.Quotient.eq.1 (h.trans (congrArg (Path.Homotopic.Quotient.trans _)
      (mk_strandLine ht hy rfl).symm))

namespace TracksAgree

variable (hu : F.TracksAgree hs hg u u')

include hu in
/-- The elements at the coupons, for the upright graphs. -/
theorem elem_eq (top : Bool) (c : Fin Γ.coupons) (i : Fin (Γ.size c)) :
    UprightGraph.elem (Γ := Γ.toUpright) (a := ⟨c, i⟩) φ (u.toUpright.couponTrack c)
        (u.toUpright.track (Γ.legStrand top ⟨c, i⟩)) =
      UprightGraph.elem (Γ := Δ.toUpright) (a := F.slot ⟨c, i⟩) φ
        (u'.toUpright.couponTrack (F.coupon c))
          (u'.toUpright.track (Δ.legStrand top (F.slot ⟨c, i⟩))) := by
  cases top
  · exact (u.elem_false c i).trans ((hu.inElem_eq c i).symm.trans (u'.elem_false _ _).symm)
  · exact (u.elem_true c i).trans ((hu.outElem_eq c i).symm.trans (u'.elem_true _ _).symm)

variable (iso : ∀ r, u.colour r ≅ u'.colour (F.strand r))

/-- The isomorphism of the objects of a base of a coupon. -/
def baseIso (c : Fin Γ.coupons) (top : Bool) :
    UprightGraph.base (Γ := Γ.toUpright) φ S u.toUpright.track u.colour
        (u.toUpright.couponTrack c) top ≅
      UprightGraph.base (Γ := Δ.toUpright) φ S u'.toUpright.track u'.colour
        (u'.toUpright.couponTrack (F.coupon c)) top :=
  tensorIso (𝟭 C) (F.size_eq c) fun i => (S.action.congrIso (hu.elem_eq top c i)).app _ ≪≫
    (S.action.F _).mapIso (iso _ ≪≫ eqToIso (congrArg u'.colour (F.strand_legStrand top ⟨c, i⟩)))

theorem exists_baseIso_baseRowIso_eq (c : Fin Γ.coupons) (top : Bool) {a : Fin (Γ.size c) → G} (ha)
    {a' : Fin (Δ.size (F.coupon c)) → G} (ha') :
    ∃ E : rowObj S (fun r => u'.colour (F.strand r))
        (List.ofFn fun i => (a i, Γ.legStrand top ⟨c, i⟩)) =
      rowObj S u'.colour (List.ofFn fun i => (a' i, Δ.legStrand top ⟨F.coupon c, i⟩)),
    (hu.baseIso iso c top).hom ≫
        (baseRowIso u'.toUpright.track u'.colour (u'.toUpright.couponTrack _) top ha').hom =
      (baseRowIso u.toUpright.track u.colour (u.toUpright.couponTrack c) top ha).hom ≫
        rowMap S _ (fun _ r => (iso r).hom) ≫ eqToHom E := by
  have key : ∀ {b b' d d' : G} {A A' A'' : C} (h : b = b') (hd : b = d) (hd' : b' = d')
      (θ : A ≅ A') (e : A' = A'') (E : (S.action.F d).obj A' = (S.action.F d').obj A''),
      ((S.action.congrIso h).app A ≪≫ (S.action.F b').mapIso (θ ≪≫ eqToIso e)).hom ≫
          (eqToIso (congrArg (fun b => (S.action.F b).obj A'') hd')).hom =
        (eqToIso (congrArg (fun b => (S.action.F b).obj A) hd)).hom ≫
          (S.action.F d).map θ.hom ≫ eqToHom E := by
    rintro b _ _ _ A A' _ rfl rfl rfl θ rfl E
    simp [GroupAction.congrIso]
  refine exists_rowIso_rename_of_eq S F.strand (fun r => (iso r).hom) (F.size_eq c)
    (fun i => Prod.ext ((ha' _).symm.trans ((hu.elem_eq top c i).symm.trans (ha i)))
      (F.strand_legStrand top ⟨c, i⟩).symm) _ _ _ fun i => ?_
  exact key (hu.elem_eq top c i) (ha i) (ha' _) (iso _)
    (congrArg u'.colour (F.strand_legStrand top ⟨c, i⟩)) _

/-- **The colouring of an embedded graph is that of the larger one** if the tracks go along and the
morphisms of the coupons agree. -/
def colouringIso (h : ∀ c, u.toUpright.hom c ≫ (hu.baseIso iso c true).hom =
    (hu.baseIso iso c false).hom ≫ u'.toUpright.hom (F.coupon c)) : F.toPart.ColouringIso u u' where
  iso := iso
  degree_eq := hu.degree_eq
  inElem_eq := hu.inElem_eq
  outElem_eq := hu.outElem_eq
  hom_heq c := by
    have key : ∀ {A A' B B' P P' Q Q' Z Z' : C} {f : P ⟶ Q} {f' : P' ⟶ Q'} {a : A ≅ P} {b : B ≅ Q}
        {a' : A' ≅ P'} {b' : B' ≅ Q'} {s : A ⟶ A'} {t : B ⟶ B'} {m : P ⟶ Z} {m' : Z ⟶ P}
        {n : Q ⟶ Z'}, m' ≫ m = 𝟙 Z → (∃ E, s ≫ a'.hom = a.hom ≫ m ≫ eqToHom E) →
          (∃ E, t ≫ b'.hom = b.hom ≫ n ≫ eqToHom E) →
            (a.hom ≫ f ≫ b.inv) ≫ t = s ≫ a'.hom ≫ f' ≫ b'.inv → m' ≫ f ≫ n ≍ f' := by
      rintro A A' B B' P P' Q Q' _ _ f f' a b a' b' s t m m' n hm ⟨rfl, hs⟩ ⟨rfl, ht⟩ h
      refine heq_of_eq ?_
      rw [eqToHom_refl, Category.comp_id] at hs ht
      have hn : n ≫ b'.inv = b.inv ≫ t := by
        rw [Iso.comp_inv_eq, Category.assoc, ht, Iso.inv_hom_id_assoc]
      have e : f ≫ n = m ≫ f' := by
        rw [← cancel_epi a.hom, ← Category.assoc a.hom m, ← hs, ← cancel_mono b'.inv]
        simpa [hn] using h
      rw [e, ← Category.assoc, hm, Category.id_comp]
    refine key ?_ (hu.exists_baseIso_baseRowIso_eq iso c false _ _)
      (hu.exists_baseIso_baseRowIso_eq iso c true _ _) (h c)
    refine (rowMap_comp S _ _ _).trans ?_
    simp only [Iso.inv_hom_id]
    exact rowMap_id S _

end TracksAgree

end Embedding

end FurtherTheorems.GraphHQFT.CutGraph

end
