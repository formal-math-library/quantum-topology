/-
Right-angled Artin groups are bi-orderable.
-/
import Canon.Lemmas.GroupTheory.BiOrder.MagnusRename
import Canon.Lemmas.GroupTheory.BiOrder.Semidirect
import Canon.Lemmas.GroupTheory.RightAngledArtinGroup.Words
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Right-angled Artin groups are bi-orderable

Induction on the number of vertices. For a vertex `v` let `B` be the group of the remaining
vertices and `r` its retraction that kills the vertices not adjacent to `v`; the image of `r`
commutes with `v`. The group embeds in `F ⋊ B`, where `F` is free on the kernel `N` of `r` and
`b` sends the letter `n` to `b n r(b)⁻¹`. A bi-ordering of `B` orders `N` compatibly with this
action, so the Magnus order of `F` is invariant and the semidirect product is bi-orderable.
-/

namespace SimpleGraph.RightAngledArtinGroup

universe u

variable {V : Type u} {H : Type*} [Group H] {G : SimpleGraph V}

/-- A family of elements that commute along the edges gives a homomorphism of the group. -/
theorem exists_hom_of_commute (f : V → H) (hf : ∀ a b, G.Adj a b → Commute (f a) (f b)) :
    ∃ φ : G.RightAngledArtinGroup →* H, ∀ a, φ (G.artinGenerator a) = f a := by
  refine ⟨PresentedGroup.toGroup (f := f) (rels := G.edgeCommutators) ?_,
    fun a => PresentedGroup.toGroup.of _⟩
  rintro r ⟨a, b, hab, rfl⟩
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
  rw [(hf a b hab).eq, mul_inv_cancel_right, mul_inv_cancel]

/-- Two homomorphisms that agree on the generators agree. -/
theorem hom_apply_eq {φ ψ : G.RightAngledArtinGroup →* H}
    (h : ∀ a, φ (G.artinGenerator a) = ψ (G.artinGenerator a)) (x : G.RightAngledArtinGroup) :
    φ x = ψ x :=
  DFunLike.congr_fun (PresentedGroup.ext h) x

/-- A retraction `r` of a group lets it act on the kernel of `r` by `b • n = b n r(b)⁻¹`. -/
@[implicit_reducible]
def kerAction {B : Type*} [Group B] (r : B →* B) (hr : ∀ b, r (r b) = r b) :
    MulAction B r.ker where
  smul b n := ⟨b * n * (r b)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hr, MonoidHom.mem_ker.mp n.2, mul_one,
      mul_inv_cancel]⟩
  one_smul n := Subtype.ext (by
    change (1 : B) * n * (r 1)⁻¹ = n
    simp)
  mul_smul a b n := Subtype.ext (by
    change a * b * n * (r (a * b))⁻¹ = a * (b * n * (r b)⁻¹) * (r a)⁻¹
    simp [mul_assoc])

/-- Right-angled Artin groups with finitely many vertices are bi-orderable, by induction on the
number of vertices. -/
theorem biOrderable_of_card (n : ℕ) : ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
    Nat.card V = n → Group.BiOrderable G.RightAngledArtinGroup := by
  induction n with
  | zero =>
    intro V _ G hV
    have : IsEmpty V := (Nat.card_eq_zero.mp hV).resolve_right (not_infinite_iff_finite.mpr ‹_›)
    have : Subsingleton G.RightAngledArtinGroup := ⟨fun a b => by
      rw [← MonoidHom.id_apply _ a, ← MonoidHom.id_apply _ b,
        hom_apply_eq (ψ := (1 : G.RightAngledArtinGroup →* G.RightAngledArtinGroup)) isEmptyElim a,
        hom_apply_eq (ψ := (1 : G.RightAngledArtinGroup →* G.RightAngledArtinGroup)) isEmptyElim b]
      rfl⟩
    exact ⟨fun _ _ => False,
      { trichotomous := fun a b _ _ => Subsingleton.elim a b
        irrefl := fun _ => id
        trans := fun _ _ _ h => h.elim },
      fun _ _ _ => False.elim, fun _ _ _ => False.elim⟩
  | succ n ih =>
    intro V _ G hV
    classical
    obtain ⟨v⟩ : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
    let G' := G.comap (Subtype.val : {w // w ≠ v} → V)
    have hcard : Nat.card {w // w ≠ v} = n := by
      have := Nat.card_congr (Equiv.optionSubtypeNe v)
      rw [Finite.card_option] at this
      omega
    have hB := ih G' hcard
    obtain ⟨o, hol, hor⟩ := Group.BiOrder.exists_linearOrder hB
    let : LinearOrder G'.RightAngledArtinGroup := o
    obtain ⟨incl, hincl⟩ := exists_hom_of_commute (G := G')
      (fun a => G.artinGenerator a) fun a b h => commute_artinGenerator G h
    obtain ⟨r, hr⟩ := exists_hom_of_commute (G := G')
      (fun a => if G.Adj v a then G'.artinGenerator a else 1) fun a b h => by
        by_cases ha : G.Adj v a <;> by_cases hb : G.Adj v b <;>
          simp [ha, hb, commute_artinGenerator G' h]
    have hidem : ∀ b, r (r b) = r b := fun b => hom_apply_eq (φ := r.comp r) (ψ := r) (fun a => by
      rw [MonoidHom.comp_apply, hr]
      split_ifs with h
      · rw [hr, if_pos h]
      · rw [map_one]) b
    have hcomm : ∀ b, Commute (incl (r b)) (G.artinGenerator v) := by
      intro b
      let c := MulAut.conj (G.artinGenerator v)
      have := hom_apply_eq (φ := (c.toMonoidHom.comp incl).comp r) (ψ := incl.comp r) (fun a => by
        simp only [MonoidHom.comp_apply, hr]
        split_ifs with h
        · rw [hincl]
          simp [c, (commute_artinGenerator G h).eq]
        · simp) b
      exact (mul_inv_eq_iff_eq_mul.mp (by simpa [c] using this)).symm
    let X := r.ker
    let : MulAction G'.RightAngledArtinGroup X := kerAction r hidem
    let φ : G'.RightAngledArtinGroup →* MulAut (FreeGroup X) :=
      { toFun := fun b => FreeGroup.freeGroupCongr (MulAction.toPerm b)
        map_one' := MulEquiv.ext fun x => by
          change FreeGroup.map _ x = x
          rw [show ⇑(MulAction.toPerm (1 : G'.RightAngledArtinGroup) : X ≃ X) = id from
            funext fun x => one_smul G'.RightAngledArtinGroup x, FreeGroup.map.id]
        map_mul' := fun a b => MulEquiv.ext fun x => by
          change FreeGroup.map _ x = FreeGroup.map _ (FreeGroup.map _ x)
          rw [FreeGroup.map.comp]
          exact congrArg (fun f => FreeGroup.map f x) (funext (mul_smul a b)) }
    have hmono : ∀ b : G'.RightAngledArtinGroup, StrictMono fun x : X => b • x :=
      fun b x y hxy => by
        change b * (x : G'.RightAngledArtinGroup) * (r b)⁻¹ < b * y * (r b)⁻¹
        gcongr
    have hS : Group.BiOrderable (FreeGroup X ⋊[φ] G'.RightAngledArtinGroup) :=
      Group.BiOrder.biOrderable_semidirectProduct
        (fun a b => FreeGroup.SeriesLT (FreeGroup.magnus ℤ X a).val (FreeGroup.magnus ℤ X b).val)
        { trichotomous := fun a b h1 h2 =>
            ((FreeGroup.magnus_seriesLT_trichotomy a b).resolve_left h1).resolve_right h2
          irrefl := fun _ => FreeGroup.seriesLT_irrefl _
          trans := fun _ _ _ h1 h2 => h1.trans h2 }
        (fun f _ _ h => FreeGroup.magnus_seriesLT_mul_left f h)
        (fun f _ _ h => FreeGroup.magnus_seriesLT_mul_right f h)
        (fun b _ _ h => FreeGroup.magnus_seriesLT_map_of_strictMono (σ := MulAction.toPerm b)
          (hmono b) h) hB
    let genImage : V → FreeGroup X ⋊[φ] G'.RightAngledArtinGroup := fun a =>
      if h : a = v then SemidirectProduct.inl (FreeGroup.of 1)
      else SemidirectProduct.inr (G'.artinGenerator ⟨a, h⟩)
    have hkey : ∀ a, G.Adj v a → Commute (genImage v) (genImage a) := by
      intro a hav
      have hne : a ≠ v := hav.ne'
      simp only [genImage, dif_pos, dif_neg hne, Commute, SemiconjBy]
      refine SemidirectProduct.ext ?_ (by simp)
      have hfix : (G'.artinGenerator ⟨a, hne⟩) • (1 : X) = 1 := Subtype.ext (by
        change G'.artinGenerator ⟨a, hne⟩ * 1 * (r (G'.artinGenerator ⟨a, hne⟩))⁻¹ = 1
        rw [hr, if_pos hav, mul_one, mul_inv_cancel])
      simp [φ, FreeGroup.freeGroupCongr_apply, hfix]
    obtain ⟨F, hF⟩ := exists_hom_of_commute (G := G) genImage fun a b hab => by
      rcases eq_or_ne a v with rfl | ha
      · exact hkey b hab
      rcases eq_or_ne b v with rfl | hb
      · exact (hkey a hab.symm).symm
      simp only [genImage, dif_neg ha, dif_neg hb]
      exact (commute_artinGenerator G' (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab).map _
    let fn : FreeGroup X →* G.RightAngledArtinGroup :=
      FreeGroup.lift fun x => incl x * G.artinGenerator v * (incl x)⁻¹
    let back := SemidirectProduct.lift (φ := φ) fn incl fun b => FreeGroup.ext_hom _ _ fun x => by
      have h1 : (incl (r b))⁻¹ * G.artinGenerator v * incl (r b) = G.artinGenerator v := by
        rw [((hcomm b).inv_left).eq, inv_mul_cancel_right]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, fn, φ, MonoidHom.coe_mk,
        OneHom.coe_mk, FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, FreeGroup.lift_apply_of,
        MulAut.conj_apply, MulAction.toPerm_apply]
      change incl (b * x * (r b)⁻¹) * G.artinGenerator v * (incl (b * x * (r b)⁻¹))⁻¹ = _
      conv_rhs => rw [← h1]
      simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc]
    refine Group.BiOrder.biOrderable_of_injective F
      (Function.LeftInverse.injective (g := back) fun x =>
        hom_apply_eq (φ := back.comp F) (ψ := MonoidHom.id _) (fun a => ?_) x) hS
    rw [MonoidHom.comp_apply, hF, MonoidHom.id_apply]
    rcases eq_or_ne a v with rfl | ha
    · simp [genImage, back, fn]
    · simp only [genImage, dif_neg ha, back, SemidirectProduct.lift_inr, hincl]

/-- Right-angled Artin groups with finitely many vertices are bi-orderable. -/
theorem biOrderable [Finite V] (G : SimpleGraph V) :
    Group.BiOrderable G.RightAngledArtinGroup :=
  biOrderable_of_card _ G rfl

end SimpleGraph.RightAngledArtinGroup
