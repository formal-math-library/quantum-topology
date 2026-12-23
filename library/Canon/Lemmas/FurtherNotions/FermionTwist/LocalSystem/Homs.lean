import Canon.Lemmas.FurtherNotions.FermionTwist.LocalSystem.Products
import Canon.Lemmas.Supergeometry.BumpFunctions

/-!
# Families of linear maps

If the fibres of a local system are the spaces of linear maps between those of two others, then the
functions with values in it are the families of linear maps between the functions with values in the
others.

## Main results

* `FurtherNotions.LocalSystem.Mul.injective_bilinear`: these functions are determined by the linear maps
  that they give.
* `FurtherNotions.LocalSystem.Mul.exists_bilinear_eq`: they give every family of linear maps.
-/

open TopologicalSpace Set Filter
open scoped Topology

noncomputable section

universe u

namespace FurtherNotions.LocalSystem.Mul

open Supermanifold ModuleSheaf

variable {S : Supermanifold.{u}} {L L₀ L₁ : LocalSystem S} {U : Opens S.space} (m : Mul L L₀ L₁)

/-- The bilinear maps with exchanged arguments. -/
def swap : Mul L₀ L L₁ where
  app s := (m.app s).flip
  app_parity s x y := m.app_parity s y x
  app_move s := (m.app_move s).mono fun _ h x y => h y x

/-- The product with a flat section from the right. -/
theorem bilinear_flat_right (x : L.sheaf.sections U) (e : L₀.FlatSection U) :
    m.bilinear.app U x (L₀.flat e) = m.swap.times e x := by
  refine ext_flat (f := .id S) (N := L₁.sheaf)
    (F := fun V hV => ((m.bilinear.app V).flip (L₀.flat (e.restrict hV))).toAddMonoidHom)
    (G := fun V hV => (m.swap.times (e.restrict hV)).toAddMonoidHom)
    (fun h hV x => (m.bilinear.natural h x _).symm) (fun h hV x => rfl) (fun V hV a f => ?_) x
  refine (m.bilinear.app_smul_left V a _ _).trans (Eq.trans ?_ (m.swap.times_smul _ a _).symm)
  exact congrArg (a • ·) ((m.bilinear_flat f _).trans (m.swap.times_flat _ f).symm)

/-- A function with values in `L` is zero if its products with flat sections are. -/
theorem eq_zero_of_times (h : ∀ s, Function.Injective (m.app s)) {x : L.sheaf.sections U}
    (hx : ∀ (V : Opens S.space) (hV : V ≤ U) (e : L₀.FlatSection V),
      m.swap.times e (L.sheaf.restrict hV x) = 0) : x = 0 := by
  refine ext_value fun V hV l => (functionsSheaf S).ext_near fun t ht => ?_
  obtain ⟨l', hl'⟩ := LinearMap.dualMap_surjective_of_injective (h t) (l.1 ⟨t, ht⟩)
  let b := Module.finBasis ℝ (L₀.fibre t)
  let W : Opens S.space := V ⊓ (L₀.near t ⊓ L₁.near t)
  let e k : L₀.FlatSection W := (L₀.extend t (b k)).restrict (inf_le_right.trans inf_le_left)
  let q k : L₁.FlatForm W :=
    (L₁.extendForm t (l' ∘ₗ LinearMap.smulRightₗ (b.coord k))).restrict
      (inf_le_right.trans inf_le_right)
  have hW : t ∈ W := ⟨ht, L₀.mem_near t, L₁.mem_near t⟩
  have hq k (y : L₁.fibre t) : (q k).1 ⟨t, hW⟩ y = l' ((b.coord k).smulRight y) := by
    have := extendForm_extend ⟨t, L₁.mem_near t⟩ (l' ∘ₗ LinearMap.smulRightₗ (b.coord k)) y
    rw [show (L₁.extend t y).1 ⟨t, L₁.mem_near t⟩ = y from L₁.move_self t y] at this
    exact this
  obtain ⟨W', hW', ht', hl⟩ := exists_opens (FlatForm.eventually_eq (s := ⟨t, hW⟩)
    (l := l.restrict inf_le_left) (l' := ∑ k, m.swap.form (e k) (q k)) (by
      refine hl'.symm.trans (LinearMap.ext fun f => ?_)
      have hf : m.app t f = ∑ k, (b.coord k).smulRight (m.app t f (b k)) := b.ext fun k => by
        simp [Finsupp.single_apply]
      refine (congrArg l' hf).trans ((map_sum l' _ _).trans (Eq.trans ?_ (LinearMap.congr_fun
        (map_sum (FlatForm.eval ⟨t, hW⟩) (fun k => m.swap.form (e k) (q k)) _).symm f)))
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun k _ => (hq k _).symm.trans ?_
      exact congrArg (fun y => (q k).1 ⟨t, hW⟩ (m.app t f y)) (L₀.move_self t _).symm))
  refine ⟨W', hW'.trans inf_le_left, ht', ?_⟩
  have hWU : W ≤ U := inf_le_left.trans hV
  have hl₂ : l.restrict (hW'.trans inf_le_left) = (∑ k, m.swap.form (e k) (q k)).restrict hW' :=
    Subtype.ext (funext hl)
  have h₀ : value hWU (∑ k, m.swap.form (e k) (q k)) x = 0 := by
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun k _ =>
      (congrArg (value le_rfl (q k)) (hx W hWU (e k))).trans (map_zero _)
  rw [restrict_value, hl₂, ← restrict_value hWU hW', h₀, map_zero, map_zero, map_zero]

/-- Near every point a function with values in `L` is given by its products with flat sections. -/
theorem exists_times_eq (h : ∀ s, Function.Surjective (m.app s)) {V : ModuleSheaf S}
    (b : Bilinear V L₀.sheaf L₁.sheaf) (v : V.sections U) {s : S.space} (hs : s ∈ U) :
    ∃ (W : Opens S.space) (hW : W ≤ U), s ∈ W ∧ ∃ x : L.sheaf.sections W,
      ∀ (W' : Opens S.space) (h : W' ≤ W) (e : L₀.FlatSection W'), m.swap.times e
        (L.sheaf.restrict h x) = b.app W' (V.restrict (h.trans hW) v) (L₀.flat e) := by
  let b₀ := Module.finBasis ℝ (L₀.fibre s)
  let b₁ := Module.finBasis ℝ (L₁.fibre s)
  choose f hf using fun k j => h s ((b₀.coord k).smulRight (b₁ j))
  let W₀ : Opens S.space := U ⊓ (L.near s ⊓ (L₀.near s ⊓ L₁.near s))
  have hs₀ : s ∈ W₀ := ⟨hs, L.mem_near s, L₀.mem_near s, L₁.mem_near s⟩
  have h₀ : W₀ ≤ L₀.near s := inf_le_right.trans (inf_le_right.trans inf_le_left)
  have h₁ : W₀ ≤ L₁.near s := inf_le_right.trans (inf_le_right.trans inf_le_right)
  let F k j : L.FlatSection W₀ := (L.extend s (f k j)).restrict (inf_le_right.trans inf_le_left)
  let E i : L₀.FlatSection W₀ := (L₀.extend s (b₀ i)).restrict h₀
  let G j : L₁.FlatSection W₀ := (L₁.extend s (b₁ j)).restrict h₁
  obtain ⟨W, hW, hsW, hFE⟩ := exists_opens (s := (⟨s, hs₀⟩ : W₀)) (P := fun t => ∀ i k j,
    (m.swap.onFlat (E i) (F k j)).1 t = (if i = k then G j else 0 : L₁.FlatSection W₀).1 t)
    (eventually_all.2 fun i => eventually_all.2 fun k => eventually_all.2 fun j =>
      FlatSection.eventually_eq (by
        refine (congrArg₂ (fun x y => m.app s x y) (L.move_self s _) (L₀.move_self s _)).trans ?_
        rw [hf, LinearMap.smulRight_apply, Module.Basis.coord_apply, b₀.repr_self,
          Finsupp.single_apply]
        split_ifs
        · exact (one_smul ℝ _).trans (L₁.move_self s _).symm
        · exact zero_smul ℝ _))
  let c k j : S.functions W := coefficient b₁ (hW.trans h₁) j
    (b.app W (V.restrict (hW.trans inf_le_left) v) (L₀.flat ((E k).restrict hW)))
  let x : L.sheaf.sections W := ∑ k, ∑ j, c k j • L.flat ((F k j).restrict hW)
  have key (z : L₀.fibre s) : m.swap.times ((L₀.extend s z).restrict (hW.trans h₀)) x =
      b.app W (V.restrict (hW.trans inf_le_left) v)
        (L₀.flat ((L₀.extend s z).restrict (hW.trans h₀))) := by
    refine LinearMap.congr_fun (b₀.ext (f₁ := (m.swap.times.flip x) ∘ₗ
      FlatSection.restrict (hW.trans h₀) ∘ₗ L₀.extend s) (f₂ := (b.app W _) ∘ₗ L₀.flat ∘ₗ
        FlatSection.restrict (hW.trans h₀) ∘ₗ L₀.extend s) fun i => ?_) z
    change m.swap.times ((E i).restrict hW) x = b.app W _ (L₀.flat ((E i).restrict hW))
    have hx k j : m.swap.times ((E i).restrict hW) (c k j • L.flat ((F k j).restrict hW)) =
        if i = k then c k j • L₁.flat ((G j).restrict hW) else 0 := by
      have e : m.swap.onFlat ((E i).restrict hW) ((F k j).restrict hW) =
          (if i = k then G j else 0 : L₁.FlatSection W₀).restrict hW :=
        Subtype.ext (funext fun t => hFE t i k j)
      rw [times_smul, times_flat, e]
      split_ifs
      · rfl
      · rw [map_zero, map_zero, smul_zero]
    rw [eq_sum_flat b₁ (hW.trans h₁) (b.app W _ (L₀.flat ((E i).restrict hW))), map_sum,
      Finset.sum_eq_single i]
    · rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => (hx i j).trans (if_pos rfl)
    · intro k _ hk
      rw [map_sum]
      exact Finset.sum_eq_zero fun j _ => (hx k j).trans (if_neg hk.symm)
    · exact fun hi => (hi (Finset.mem_univ i)).elim
  refine ⟨W, hW.trans inf_le_left, hsW, x, fun W' h' e => L₁.sheaf.ext_near fun t ht => ?_⟩
  obtain ⟨O, hO, hO', z, hz⟩ := exists_restrict_eq_extend (h'.trans (hW.trans h₀)) e ht
  refine ⟨O, hO, hO', ?_⟩
  have k := (congrArg (L₁.sheaf.restrict (hO.trans h')) (key z)).trans (b.natural _ _ _).symm
  rw [← b.natural, V.restrict_restrict, restrict_flat, hz]
  rw [V.restrict_restrict, restrict_flat] at k
  refine Eq.trans ?_ k
  exact congrArg (fun e => m.swap.times e (L.sheaf.restrict (hO.trans h') x)) hz

/-- Products with flat sections determine the products with all functions. -/
theorem bilinear_eq {V : ModuleSheaf S} {b : Bilinear V L₀.sheaf L₁.sheaf} {v : V.sections U}
    {x : L.sheaf.sections U} (h : ∀ (W : Opens S.space) (hW : W ≤ U) (e : L₀.FlatSection W),
      m.swap.times e (L.sheaf.restrict hW x) = b.app W (V.restrict hW v) (L₀.flat e)) :
    m.bilinear.app U x = b.app U v := by
  refine LinearMap.ext fun y => ?_
  have := ext_flat (f := .id S) (N := L₁.sheaf)
    (F := fun W hW => (m.bilinear.app W (L.sheaf.restrict hW x)).toAddMonoidHom)
    (G := fun W hW => (b.app W (V.restrict hW v)).toAddMonoidHom) (fun {W W'} h hW y => ?_)
      (fun {W W'} h hW y => ?_) (fun W hW a e => ?_) y
  · rw [L.sheaf.restrict_refl, V.restrict_refl] at this
    exact this
  · refine (m.bilinear.natural h _ y).symm.trans ?_
    rw [L.sheaf.restrict_restrict]
    rfl
  · refine (b.natural h _ y).symm.trans ?_
    rw [V.restrict_restrict]
    rfl
  · have h₁ (e) := (m.bilinear_flat_right (L.sheaf.restrict hW x) e).trans (h W hW e)
    have h₂ := congrArg (L₁.sheaf.parity W) (h₁ e.flip)
    rw [m.bilinear.app_parity, b.app_parity, parity_flat, FlatSection.flip_flip] at h₂
    change m.bilinear.app W _ (a • L₀.flat e) = b.app W _ (a • L₀.flat e)
    rw [m.bilinear.app_smul_right, b.app_smul_right, h₁, h₂]

/-- Functions with values in `L` are determined by the linear maps that they give. -/
theorem injective_bilinear (h : ∀ s, Function.Bijective (m.app s)) (U : Opens S.space) :
    Function.Injective (m.bilinear.app U) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx =>
    m.eq_zero_of_times (fun s => (h s).1) fun V hV e => L₁.sheaf.ext_near fun t ht => ?_
  obtain ⟨y, W, hW, ht', hy⟩ := L₀.sheaf.exists_restrict_eq hV ht (L₀.flat e)
  refine ⟨W, hW, ht', ?_⟩
  rw [← m.bilinear_flat_right, ← m.bilinear.natural, ← hy, L.sheaf.restrict_restrict,
    m.bilinear.natural, hx, LinearMap.zero_apply, map_zero, map_zero]

/-- Every family of linear maps is given by functions with values in `L`. -/
theorem exists_bilinear_eq (h : ∀ s, Function.Bijective (m.app s)) {V : ModuleSheaf S}
    (b : Bilinear V L₀.sheaf L₁.sheaf) (v : V.sections U) :
    ∃ x, m.bilinear.app U x = b.app U v := by
  have hr {W W' : Opens S.space} (h' : W' ≤ W) (hW : W ≤ U) :
      V.restrict h' (V.restrict hW v) = V.restrict (h'.trans hW) v := V.restrict_restrict h' hW v
  refine (L.sheaf.existsUnique_of_near (U := U) (P := fun W hW x =>
    ∀ (W' : Opens S.space) (h : W' ≤ W) (e : L₀.FlatSection W'), m.swap.times e
      (L.sheaf.restrict h x) = b.app W' (V.restrict (h.trans hW) v) (L₀.flat e))
    (fun h hW x hx W' h' e => ?_) (fun x hx W' h' e => ?_) fun s hs => ?_).exists.imp
      fun x hx => m.bilinear_eq hx
  · rw [L.sheaf.restrict_restrict]
    exact hx W' _ e
  · refine L₁.sheaf.ext_near fun t ht => ?_
    obtain ⟨O, hO, ht', hx⟩ := hx t (h' ht)
    refine ⟨W' ⊓ O, inf_le_left, ⟨ht, ht'⟩, ?_⟩
    rw [← b.natural, hr, restrict_flat, ← hx _ inf_le_right]
    rfl
  · obtain ⟨W, hW, hs', x, hx⟩ := m.exists_times_eq (fun s => (h s).2) b v hs
    refine ⟨W, hW, hs', ⟨x, hx⟩, fun W' h' x y hx hy => sub_eq_zero.1
      (m.eq_zero_of_times (fun s => (h s).1) fun V hV e => ?_)⟩
    rw [map_sub, map_sub, hx, hy, sub_self]

end FurtherNotions.LocalSystem.Mul

end
