/-
A sheaf of modules on two opens that overlap where it is zero is the sum of two parts.
-/
import Canon.Lemmas.SatakeCategory.DisjointSupports
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Splitting a sheaf of modules by disjoint supports

Let two opens `W`, `W'` cover a space and let a sheaf of modules `M` have no non-zero sections on
the opens inside both. Gluing `s` on `W` and `0` on `W'` gives an idempotent endomorphism, so `M`
is the sum of a part that is zero on `W'` and a part that is zero on `W`; there are no non-zero
maps between parts of the two kinds.

## Main results

* `LanglandsSatake.eq_zero_of_isZeroOn_sup`: no maps between the two kinds.
* `LanglandsSatake.exists_splitting_of_cover`: the splitting.
-/

universe u

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace LanglandsSatake

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {M B : SheafOfModules.{u} R} {W W' : Opens X}

/-- Two sections over an open that have the same restrictions to the two opens of a cover are
equal. -/
theorem eq_of_res_eq_of_cover (hWW : W ⊔ W' = ⊤) {V : Opens X} {s t : M.val.obj (op V)}
    (h : M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op s =
      M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op t)
    (h' : M.val.map (homOfLE (inf_le_left : V ⊓ W' ≤ V)).op s =
      M.val.map (homOfLE (inf_le_left : V ⊓ W' ≤ V)).op t) : s = t := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨M.val.presheaf, M.isSheaf⟩
  let U : Bool → Opens X := fun b => cond b (V ⊓ W) (V ⊓ W')
  have hU : ∀ b, U b ≤ V := fun b => by cases b <;> exact inf_le_left
  have hcover : V ≤ iSup U := by
    intro x hx
    have hx' : x ∈ W ⊔ W' := by rw [hWW]; exact Opens.mem_top x
    rcases hx' with hw | hw
    · exact Opens.mem_iSup.2 ⟨true, hx, hw⟩
    · exact Opens.mem_iSup.2 ⟨false, hx, hw⟩
  refine F.eq_of_locally_eq' U V (fun b => homOfLE (hU b)) hcover s t fun b => ?_
  cases b
  · exact h'
  · exact h

/-- A map from a sheaf that is zero on `W'` to one that is zero on `W` vanishes, when the two
opens cover the space. -/
theorem eq_zero_of_isZeroOn_sup (hWW : W ⊔ W' = ⊤)
    (hM : ∀ V : Opens X, V ≤ W' → Subsingleton (M.val.obj (op V)))
    (hB : ∀ V : Opens X, V ≤ W → Subsingleton (B.val.obj (op V))) (f : M ⟶ B) : f = 0 := by
  ext ⟨V⟩ s
  refine eq_of_res_eq_of_cover hWW ((hB _ inf_le_right).elim _ _) ?_
  rw [← PresheafOfModules.naturality_apply]
  refine Eq.trans ?_ (map_zero (B.val.map (homOfLE (inf_le_left : V ⊓ W' ≤ V)).op).hom).symm
  exact (congrArg (f.val.app (op (V ⊓ W'))) ((hM _ (inf_le_right : V ⊓ W' ≤ W')).elim
    (M.val.map (homOfLE (inf_le_left : V ⊓ W' ≤ V)).op s : M.val.obj (op (V ⊓ W'))) 0)).trans
    (map_zero (f.val.app (op (V ⊓ W'))).hom)

variable (M) in
/-- The endomorphism that is the identity on `W` and zero on `W'`, when there are no non-zero
sections inside both. -/
theorem exists_endomorphism_of_cover (hWW : W ⊔ W' = ⊤)
    (h : ∀ V : Opens X, V ≤ W ⊓ W' → Subsingleton (M.val.obj (op V))) :
    ∃ e : M ⟶ M, ∀ (V : Opens X) (s : M.val.obj (op V)),
      M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op (e.val.app (op V) s) =
        M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op s ∧
      M.val.map (homOfLE (inf_le_left : V ⊓ W' ≤ V)).op (e.val.app (op V) s) = 0 := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨M.val.presheaf, M.isSheaf⟩
  have key : ∀ (V : Opens X) (s : M.val.obj (op V)), ∃ t : M.val.obj (op V),
      M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op t =
        M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op s ∧
      M.val.map (homOfLE (inf_le_left : V ⊓ W' ≤ V)).op t = 0 := by
    intro V s
    let U : Bool → Opens X := fun b => cond b (V ⊓ W) (V ⊓ W')
    have hU : ∀ b, U b ≤ V := fun b => by cases b <;> exact inf_le_left
    have hcover : V ≤ iSup U := by
      intro x hx
      have hx' : x ∈ W ⊔ W' := by rw [hWW]; exact Opens.mem_top x
      rcases hx' with hw | hw
      · exact Opens.mem_iSup.2 ⟨true, hx, hw⟩
      · exact Opens.mem_iSup.2 ⟨false, hx, hw⟩
    let sf : ∀ b, M.val.obj (op (U b)) := fun b => match b with
      | true => M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op s
      | false => 0
    obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' U V (fun b => homOfLE (hU b)) hcover sf
      fun a b => by
        cases a <;> cases b
        · rfl
        · exact (h _ (le_inf (inf_le_right.trans inf_le_right)
            (inf_le_left.trans inf_le_right))).elim _ _
        · exact (h _ (le_inf (inf_le_left.trans inf_le_right)
            (inf_le_right.trans inf_le_right))).elim _ _
        · rfl
    exact ⟨t, ht true, ht false⟩
  choose t ht ht' using key
  let app : ∀ V : (Opens X)ᵒᵖ, M.val.obj V ⟶ M.val.obj V := fun ⟨V⟩ => ModuleCat.ofHom
    (Y := M.val.obj (op V))
    { toFun := t V
      map_add' := fun a b => eq_of_res_eq_of_cover hWW
        (by simp only [map_add, ht]) (by simp only [map_add, ht', add_zero])
      map_smul' := fun r a => eq_of_res_eq_of_cover hWW
        (by simp only [RingHom.id_apply, PresheafOfModules.map_smul, ht])
        (by simp only [RingHom.id_apply, PresheafOfModules.map_smul, ht', smul_zero]) }
  refine ⟨⟨⟨app, fun {U V} i => ?_⟩⟩, fun V s => ⟨ht V s, ht' V s⟩⟩
  obtain ⟨U⟩ := U
  obtain ⟨V⟩ := V
  refine ModuleCat.hom_ext (LinearMap.ext fun (s : M.val.obj (op U)) => ?_)
  change t V (M.val.map i s) = M.val.map i (t U s)
  have hle : V ≤ U := leOfHom i.unop
  refine eq_of_res_eq_of_cover hWW ((ht V _).trans ?_) ((ht' V _).trans ?_)
  · rw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]
    have := congrArg (M.val.map (homOfLE (inf_le_inf_right W hle : V ⊓ W ≤ U ⊓ W)).op) (ht U s)
    rw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply] at this
    exact this.symm
  · rw [← PresheafOfModules.map_comp_apply]
    have := congrArg (M.val.map (homOfLE (inf_le_inf_right W' hle : V ⊓ W' ≤ U ⊓ W')).op).hom
      (ht' U s)
    exact ((map_zero _).symm.trans this.symm).trans (M.val.map_comp_apply _ _ _).symm

/-- Sections on an open inside `W` are not changed by restriction to the trace of `W`. -/
theorem injective_res_of_le {V : Opens X} (hV : V ≤ W) :
    Function.Injective (M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op) := by
  intro a b hab
  have := congrArg (M.val.map (homOfLE (le_inf le_rfl hV : V ≤ V ⊓ W)).op) hab
  rw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply] at this
  have hid : ∀ c, M.val.map ((homOfLE (inf_le_left : V ⊓ W ≤ V)).op ≫
      (homOfLE (le_inf le_rfl hV : V ≤ V ⊓ W)).op) c = c := fun c =>
    congr(($(M.val.presheaf.map_id (op V))) c)
  exact (hid a).symm.trans (this.trans (hid b))

/-- A retract, through an endomorphism that kills the sections inside `W'`, has none there. -/
theorem subsingleton_of_retract {e : M ⟶ M} {Y : SheafOfModules.{u} R} {i : Y ⟶ M} {r : M ⟶ Y}
    (hri : i ≫ r = 𝟙 Y) (hir : r ≫ i = e)
    (he : ∀ (V : Opens X) (s : M.val.obj (op V)), V ≤ W' → e.val.app (op V) s = 0)
    (V : Opens X) (hV : V ≤ W') : Subsingleton (Y.val.obj (op V)) := by
  refine ⟨fun a b => ?_⟩
  have h : ∀ c : Y.val.obj (op V), c = 0 := fun c => by
    have h1 : r.val.app (op V) (i.val.app (op V) c) = c :=
      congrArg (fun q : Y ⟶ Y => q.val.app (op V) c) hri
    have h2 : i.val.app (op V) c = 0 := by
      have h3 : i.val.app (op V) (r.val.app (op V) (i.val.app (op V) c)) =
          e.val.app (op V) (i.val.app (op V) c) :=
        congrArg (fun q : M ⟶ M => q.val.app (op V) (i.val.app (op V) c)) hir
      rw [h1, he V _ hV] at h3
      exact h3
    rw [← h1, h2, map_zero]
  rw [h a, h b]

/-- **The splitting by disjoint supports.** -/
theorem exists_splitting_of_cover (hWW : W ⊔ W' = ⊤)
    (h : ∀ V : Opens X, V ≤ W ⊓ W' → Subsingleton (M.val.obj (op V))) :
    ∃ (Y Y' : SheafOfModules.{u} R) (i : Y ⟶ M) (r : M ⟶ Y) (i' : Y' ⟶ M) (r' : M ⟶ Y'),
      i ≫ r = 𝟙 Y ∧ i' ≫ r' = 𝟙 Y' ∧ r ≫ i + r' ≫ i' = 𝟙 M ∧
      (∀ V : Opens X, V ≤ W' → Subsingleton (Y.val.obj (op V))) ∧
      ∀ V : Opens X, V ≤ W → Subsingleton (Y'.val.obj (op V)) := by
  obtain ⟨e, he⟩ := exists_endomorphism_of_cover M hWW h
  have he0 : ∀ (V : Opens X) (s : M.val.obj (op V)), V ≤ W' → e.val.app (op V) s = 0 :=
    fun V s hV => injective_res_of_le hV ((he V s).2.trans (map_zero _).symm)
  have he1 : ∀ (V : Opens X) (s : M.val.obj (op V)), V ≤ W → e.val.app (op V) s = s :=
    fun V s hV => injective_res_of_le hV (he V s).1
  have hee : e ≫ e = e := by
    ext ⟨V⟩ s
    exact eq_of_res_eq_of_cover hWW (he V _).1
      ((he V _).2.trans (he V s).2.symm)
  have hff : (𝟙 M - e) ≫ (𝟙 M - e) = 𝟙 M - e := by
    simp [Preadditive.comp_sub, Preadditive.sub_comp, hee]
  obtain ⟨Y, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split M e hee
  obtain ⟨Y', i', r', hir', hri'⟩ := IsIdempotentComplete.idempotents_split M (𝟙 M - e) hff
  refine ⟨Y, Y', i, r, i', r', hir, hir', by rw [hri, hri']; abel,
    subsingleton_of_retract hir hri he0, subsingleton_of_retract hir' hri' fun V s hV => ?_⟩
  change s - e.val.app (op V) s = 0
  rw [he1 V s hV, sub_self]

end LanglandsSatake

end
