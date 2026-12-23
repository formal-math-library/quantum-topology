/-
Capping a circle beside rims that it does not touch.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.CapBoundary
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.CapCritical
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.CapInjective
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Insert
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Range

/-!
# Capping a circle beside rims

Capping a circle that touches no rim makes it a rim apart from the others.  This is a
quasi-isomorphism.

## Main results

* `FurtherNotions.CircleCap.isHomologyIso_cap_freeRims`: the quasi-isomorphism.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem List
open ChainFactorization.CellList (boundaryChain)

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ} {α X : OpenClosedBoundary L}
  {b : L}

variable {J : Set (Fin X.numOpen)}

/-- The intervals beside the last circle. -/
abbrev circleRims (J : Set (Fin X.numOpen)) : Set (Fin (X.union (circleBoundary L)).numOpen) :=
  Fin.castAdd 0 '' J

/-- The intervals beside the last one. -/
abbrev slotRims (b : L) (J : Set (Fin X.numOpen)) : Set (Fin (X.union (capInterval b)).numOpen) :=
  Fin.castAdd 1 '' J

/-- The items beside the annulus have the same rims after capping. -/
theorem next_besideInterval (post : CellList α (X.union (circleBoundary L))) :
    CellList.next (post.map (besideInterval X b)) = post.next ∧
      CellList.opposite (post.map (besideInterval X b)) = post.opposite ∧
        outSlots (post.map (besideInterval X b)) (slotRims b J) =
          outSlots post (circleRims J) := by
  refine ⟨?_, ?_, Set.ext fun s => ?_⟩
  · rw [CellList.next_eq, CellList.next_eq, map_map (f := besideInterval X b)]
    refine congrArg (fun W : List (List ℕ) => (W.map formPerm).prod) (map_congr_left fun y _ => ?_)
    cases y <;> first | rfl | (simp only [Function.comp_apply, besideInterval]; split <;> rfl)
  · rw [CellList.opposite_eq, CellList.opposite_eq, map_map (f := besideInterval X b)]
    refine congrArg (fun W : List (List ℕ) => (W.map formPerm).prod) (map_congr_left fun y _ => ?_)
    cases y <;> first | rfl | (simp only [Function.comp_apply, besideInterval]; split <;> rfl)
  · constructor
    · rintro ⟨_, ⟨o, ho, rfl⟩, h⟩
      obtain ⟨y, hy, e⟩ := mem_map.1 h
      cases y with
      | openOut o' t =>
        obtain ⟨e', rfl⟩ := openOut.inj e
        exact ⟨o', ⟨o, ho, Fin.ext (congrArg Fin.val e').symm⟩, hy⟩
      | annulus c w => rw [besideInterval] at e; split at e <;> cases e
      | _ => simp [besideInterval] at e
    · rintro ⟨_, ⟨o, ho, rfl⟩, h⟩
      exact ⟨_, ⟨o, ho, rfl⟩, mem_map.2 ⟨_, h, rfl⟩⟩

/-- **The rims of the terms of a capped surface.** -/
theorem hasApartRims_capTerm_iff (hX : X.numClosed = 0) {v x y p q : ℕ} {w : ℕ × Option L}
    {P B R : List (ℕ × Option L)} {post : CellList α (X.union (circleBoundary L))}
    (hl : CellList.IsNodal (annulus (capCircle X) (w :: (P ++ B ++ R)) :: post))
    (ht : (capTerm X b v x y p q w P B R post).IsNodal) :
    HasApartRims (capTerm X b v x y p q w P B R post) (capSlot X b) (slotRims b J) ↔
      HasFreeRims (annulus (capCircle X) (w :: (P ++ B ++ R)) :: post) (circleRims J) := by
  obtain ⟨h₁, h₂, h₃⟩ := next_besideInterval (b := b) (J := J) post
  rw [capTerm, hasApartRims_insert_iff (P := P.map Prod.fst) (B := B.map Prod.fst)
    (Q := R.map Prod.fst) (w := w.1) (c := annulus (capCircle X) (w :: (P ++ B ++ R))) ht (by simp)
    (by simp) (by simp [word]) rfl h₁ h₂ hl h₃ ?_]
  · constructor
    · refine fun ⟨h, h'⟩ => ⟨h, fun c W hW => ?_⟩
      rcases mem_cons.1 hW with e | hW
      · rw [annulus.injEq] at e
        rw [e.2]
        exact h'
      · exact absurd (annulusIndex_eq_none hX hl _ hW) (by simp [annulusIndex])
    · exact fun h => ⟨h.hasRims, h.notMem _ _ mem_cons_self⟩
  · rintro ⟨o, -, h⟩
    have := congrArg Fin.val h
    simp at this
    omega

/-- **Capping a surface** gives only surfaces whose other rims are apart from the new one, or none
of these. -/
theorem cap_chainClass_mem_proj (hX : X.numClosed = 0) {l : CellList α (X.union (circleBoundary L))}
    (hl : l.IsNodal) :
    (HasFreeRims l (circleRims J) → cap K d α X b (chainClass K d l) ∈ LinearMap.range
      ((isInvariant_hasApartRims (o := capSlot X b) (J := slotRims b J)).proj K d)) ∧
    (¬ HasFreeRims l (circleRims J) → cap K d α X b (chainClass K d l) ∈ LinearMap.ker
      ((isInvariant_hasApartRims (o := capSlot X b) (J := slotRims b J)).proj K d)) := by
  set T := isInvariant_hasApartRims (α := α) (o := capSlot X b) (J := slotRims b J)
  -- the annulus comes first
  obtain ⟨y, hy, hyc⟩ := mem_filterMap.1 (hl.annulus_perm.mem_iff.2 (mem_finRange (capCircle X)))
  obtain ⟨post, hp, -⟩ := exists_perm_cons hy
  obtain ⟨w, rfl⟩ : ∃ w, y = annulus (capCircle X) w := by
    cases y <;> simp [annulusIndex] at hyc
    exact ⟨_, by rw [hyc]⟩
  have hl' := hl.of_perm hp
  obtain ⟨u, hu⟩ := (IsSame.perm (K := K) (d := d) hl hp).chainClass_eq
  have e : HasFreeRims l (circleRims J) ↔
      HasFreeRims (annulus (capCircle X) w :: post) (circleRims J) :=
    ⟨fun h => h.of_perm hl hp, fun h => h.of_perm hl' hp.symm⟩
  rw [hu, map_smul, e]
  obtain ⟨w, rest, rfl⟩ := exists_cons_of_ne_nil (hl'.annulus_ne_nil _ _ mem_cons_self)
  obtain ⟨v, x, y, p, q, hs⟩ := exists_fresh_five hl'.nodup_slots
  obtain ⟨ht, hS⟩ := cap_annulus (K := K) (d := d) (b := b) hX hl' hs
  have key (S : Submodule K (SurfaceChains K d α (X.union (capInterval b))))
      (h : ∀ P B R, P ++ B ++ R = rest →
        chainClass K d (capTerm X b v x y p q w P B R post) ∈ S) :
      ((u : ℤ) : K) • cap K d α X b (chainClass K d (annulus (capCircle X) (w :: rest) :: post)) ∈
        S := by
    obtain ⟨u, hu⟩ := hS S fun P B R h' _ => h P B R h'
    exact S.smul_mem _ ((S.sub_mem_iff_left
      ((units_smul_mem_iff u).2 (h [] rest [] (by simp)))).1 hu)
  refine ⟨fun h => key _ fun P B R h' => ?_, fun h => key _ fun P B R h' => ?_⟩
  · subst h'
    exact ⟨_, T.proj_chainClass (ht _ _ _ rfl)
      ((hasApartRims_capTerm_iff hX hl' (ht _ _ _ rfl)).2 h)⟩
  · subst h'
    exact T.proj_chainClass_of_not (ht _ _ _ rfl)
      (mt (hasApartRims_capTerm_iff hX hl' (ht _ _ _ rfl)).1 h)

/-- The part of a capped chain of surfaces with apart rims is a capped chain. -/
theorem proj_cap_mem (hX : X.numClosed = 0) (x : SurfaceChains K d α (X.union (circleBoundary L))) :
    (isInvariant_hasApartRims (o := capSlot X b) (J := slotRims b J)).proj K d
      (cap K d α X b x) ∈ (freeRimChains K d α (circleRims J)).map (cap K d α X b) := by
  set T := isInvariant_hasApartRims (α := α) (o := capSlot X b) (J := slotRims b J)
  set N := (freeRimChains K d α (circleRims J)).map (cap K d α X b)
  refine (Submodule.Quotient.mk_eq_zero N).1 (LinearMap.congr_fun
    (f := N.mkQ ∘ₗ T.proj K d ∘ₗ cap K d α X b) (g := 0) (surfaceChains_ext fun l hl => ?_) x)
  refine (Submodule.Quotient.mk_eq_zero N).2 ?_
  by_cases h : HasFreeRims l (circleRims J)
  · obtain ⟨y, hy⟩ := (cap_chainClass_mem_proj (K := K) (d := d) (b := b) hX hl).1 h
    rw [LinearMap.comp_apply, ← hy, T.proj_proj, hy]
    exact ⟨_, Submodule.subset_span ⟨l, hl, h, rfl⟩, rfl⟩
  · rw [LinearMap.comp_apply, LinearMap.mem_ker.1 ((cap_chainClass_mem_proj hX hl).2 h)]
    exact zero_mem N

/-- **The chains of surfaces whose circle touches no rim** are those that are capped to surfaces
with rims apart from the new one. -/
theorem mem_freeRimChains_iff (hX : X.numClosed = 0)
    {x : SurfaceChains K d α (X.union (circleBoundary L))} :
    x ∈ freeRimChains K d α (circleRims J) ↔ cap K d α X b x ∈ LinearMap.range
      ((isInvariant_hasApartRims (o := capSlot X b) (J := slotRims b J)).proj K d) := by
  constructor
  · refine fun h => (Submodule.span_le (p := Submodule.comap (cap K d α X b) (LinearMap.range
      ((isInvariant_hasApartRims (o := capSlot X b) (J := slotRims b J)).proj K d)))).2 ?_ h
    rintro _ ⟨l, hl, h, rfl⟩
    exact (cap_chainClass_mem_proj hX hl).1 h
  · rintro ⟨y, hy⟩
    obtain ⟨x', hx', e⟩ := proj_cap_mem (b := b) (J := J) hX x
    rw [← hy, IsInvariant.proj_proj, hy] at e
    exact cap_injective hX e ▸ hx'

/-- A chain is capped to surfaces with rims apart from the new one if and only if it is a chain of
surfaces whose circle touches no rim. -/
theorem cap_mem_apartRimChains_iff (hX : X.numClosed = 0)
    {x : SurfaceChains K d α (X.union (circleBoundary L))} :
    cap K d α X b x ∈ apartRimChains K d α (capSlot X b) (slotRims b J) ↔
      x ∈ freeRimChains K d α (circleRims J) := by
  rw [← range_proj_hasApartRims]
  exact (mem_freeRimChains_iff hX).symm

/-- Capped surfaces have no circles. -/
theorem numClosed_capped (hX : X.numClosed = 0) (b : L) :
    (X.union (capInterval b)).numClosed = 0 := hX

/-- The boundary keeps the chains of surfaces whose circle touches no rim. -/
theorem boundary_mem_freeRimChains (hX : X.numClosed = 0) (b : L)
    {x : SurfaceChains K d α (X.union (circleBoundary L))}
    (hx : x ∈ freeRimChains K d α (circleRims J)) :
    boundaryChain K d _ _ x ∈ freeRimChains K d α (circleRims J) := by
  rw [← cap_mem_apartRimChains_iff hX (b := b)] at hx ⊢
  have h := boundary_mem_apartRimChains (numClosed_capped hX b) hx
  rw [boundaryChain_cap] at h
  rw [exists_unit_smul (x := ((d.negOnePow : ℤ) : K) • cap K d α X b _) rfl]
  exact Submodule.smul_mem _ _ h

/-- **Capping a circle that touches no rim** is a quasi-isomorphism to the chains of surfaces with
the new rim apart from the others. -/
theorem isHomologyIso_cap_freeRims (hα : α.numClosed = 0) (hX : X.numClosed = 0) :
    IsHomologyIso
      ((boundaryChain K d α (X.union (circleBoundary L))).restrict
        fun _ hx => boundary_mem_freeRimChains (J := J) hX b hx)
      ((((d.negOnePow : ℤ) : K) • boundaryChain K d α (X.union (capInterval b))).restrict
        fun _ hx => (apartRimChains K d α (capSlot X b) (slotRims b J)).smul_mem _
          (boundary_mem_apartRimChains (numClosed_capped hX b) hx))
      ((cap K d α X b).restrict fun _ hx => (cap_mem_apartRimChains_iff hX).2 hx) := by
  set T := isInvariant_hasApartRims (α := α) (o := capSlot X b) (J := slotRims b J)
  have hproj {x : SurfaceChains K d α (X.union (capInterval b))}
      (hx : x ∈ apartRimChains K d α (capSlot X b) (slotRims b J)) : T.proj K d x = x := by
    rw [← range_proj_hasApartRims] at hx
    obtain ⟨y, rfl⟩ := hx
    exact T.proj_proj y
  refine isHomologyIso_rimChains isKept_hasApartRims (numClosed_capped hX b) d.negOnePow
    (ι := (cap K d α X b).domRestrict (freeRimChains K d α (circleRims J)))
    (fun x => ?_) (fun x y h => Subtype.ext (cap_injective hX h)) (fun x => ?_) fun z hz => ?_
  · exact exists_unit_smul (boundaryChain_cap K d b x.1)
  · obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (cap_mem hX x.1)
    have hx := hproj ((cap_mem_apartRimChains_iff hX).2 x.2)
    rw [LinearMap.domRestrict_apply, ← hx, ← e, map_add]
    exact Submodule.add_mem_sup (T.proj_mem_chainsOf hy) (T.proj_mem_chainsOf hz)
  · have hz' := hproj (pivotChains_sup_le (Submodule.mem_sup_right hz))
    obtain ⟨y, hy, _, ⟨x, rfl⟩, e⟩ := Submodule.mem_sup.1 (criticalChains_le hα hX
      ((chainsOf_le_iff (N := criticalChains K d (capSlot X b) fun _ => True)).2
        (fun l s h => chainClass_mem_chainsOf ⟨⟨h.1.1, trivial⟩, h.2⟩) hz))
    obtain ⟨x', hx', e'⟩ := proj_cap_mem (b := b) (J := J) hX x
    rw [← hz', ← e, map_add]
    exact Submodule.add_mem_sup (T.proj_mem_chainsOf hy) ⟨⟨x', hx'⟩, e'⟩

end FurtherNotions.CircleCap

end
