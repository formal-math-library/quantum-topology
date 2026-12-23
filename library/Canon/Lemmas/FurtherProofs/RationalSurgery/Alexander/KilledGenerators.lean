/-
A presentation with some generators set to one.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Burau.MultiFox

/-!
# A presentation with some generators set to one

Let `G` be presented by generators `x_a`, `a : α`, and relators, let `e : β → α` be injective and
let `ρ` be the map of free groups that sends `x_(e b)` to `y_b` and the other generators to `1`
(`Alexander.keepGen`).  The quotient of `G` by the other generators is presented by the generators
`y_b` and the images of the relators (`Alexander.exists_presentation_keepGen`), and the free
differential of an image is the free differential of the word with the columns of the other
generators left out (`Alexander.multiRow_keepGen`).
-/

namespace FurtherProofs.RationalSurgery.Alexander

open _root_.AddMonoidAlgebra

variable {α β : Type*}

/-- The map of free groups that keeps the generators in the range of `e` and sends the others
to `1`. -/
noncomputable def keepGen (e : β → α) : FreeGroup α →* FreeGroup β :=
  FreeGroup.lift (Function.extend e FreeGroup.of fun _ => 1)

/-- A kept generator. -/
theorem keepGen_of_apply {e : β → α} (he : Function.Injective e) (b : β) :
    keepGen e (FreeGroup.of (e b)) = FreeGroup.of b := by
  rw [keepGen, FreeGroup.lift_apply_of, he.extend_apply]

/-- A generator that is set to one. -/
theorem keepGen_of_notMem {e : β → α} {a : α} (ha : a ∉ Set.range e) :
    keepGen e (FreeGroup.of a) = 1 := by
  rw [keepGen, FreeGroup.lift_apply_of, Function.extend_apply' _ _ _ ha]

/-- **The quotient by the other generators.**  If `j` is a surjection of the presented group whose
kernel is generated, as a normal subgroup, by generators outside the range of `e`, all of which
`j` kills, then its target is presented by the kept generators and the images of the relators. -/
theorem exists_presentation_keepGen {G G' : Type*} [Group G] [Group G'] {ι : Type*}
    {e : β → α} (he : Function.Injective e) (r : ι → FreeGroup α) (π : FreeGroup α →* G)
    (hπ : Function.Surjective π) (hker : π.ker = Subgroup.normalClosure (Set.range r))
    (j : G →* G') (hj : Function.Surjective j)
    (hkill : ∀ a ∉ Set.range e, j (π (FreeGroup.of a)) = 1)
    (hjker : j.ker ≤ Subgroup.normalClosure (π '' (FreeGroup.of '' (Set.range e)ᶜ))) :
    ∃ π' : FreeGroup β →* G', (∀ b, π' (FreeGroup.of b) = j (π (FreeGroup.of (e b)))) ∧
      π'.comp (keepGen e) = j.comp π ∧ Function.Surjective π' ∧
        π'.ker = Subgroup.normalClosure (Set.range fun i => keepGen e (r i)) := by
  set π' : FreeGroup β →* G' := FreeGroup.lift fun b => j (π (FreeGroup.of (e b))) with hπ'
  have hof : ∀ b, π' (FreeGroup.of b) = j (π (FreeGroup.of (e b))) := fun b => by
    rw [hπ', FreeGroup.lift_apply_of]
  have hcomp : π'.comp (keepGen e) = j.comp π := by
    refine FreeGroup.ext_hom _ _ fun a => ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
    by_cases ha : a ∈ Set.range e
    · obtain ⟨b, rfl⟩ := ha
      rw [keepGen_of_apply he, hof]
    · rw [keepGen_of_notMem ha, map_one, hkill a ha]
  refine ⟨π', hof, hcomp, fun g => ?_, le_antisymm (fun u hu => ?_)
    (Subgroup.normalClosure_le_normal ?_)⟩
  · obtain ⟨h, rfl⟩ := hj g
    obtain ⟨w, rfl⟩ := hπ h
    exact ⟨keepGen e w, DFunLike.congr_fun hcomp w⟩
  · set N := Subgroup.normalClosure (Set.range fun i => keepGen e (r i))
    -- a lift of `u` along the section of `keepGen e`
    set w : FreeGroup α := FreeGroup.map e u with hw
    have hwu : keepGen e w = u := by
      have h : (keepGen e).comp (FreeGroup.map e) = MonoidHom.id (FreeGroup β) :=
        FreeGroup.ext_hom _ _ fun b => by
          rw [MonoidHom.comp_apply, FreeGroup.map.of, keepGen_of_apply he, MonoidHom.id_apply]
      exact DFunLike.congr_fun h u
    have h1 : π w ∈ Subgroup.normalClosure (π '' (FreeGroup.of '' (Set.range e)ᶜ)) := by
      refine hjker ?_
      rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, ← hcomp, MonoidHom.comp_apply, hwu]
      exact hu
    rw [← Subgroup.map_normalClosure _ π hπ] at h1
    obtain ⟨v, hv, hvw⟩ := Subgroup.mem_map.1 h1
    have h2 : v⁻¹ * w ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hvw, inv_mul_cancel]
    have h3 : Subgroup.normalClosure (FreeGroup.of '' (Set.range e)ᶜ) ≤ N.comap (keepGen e) :=
      Subgroup.normalClosure_le_normal fun z ⟨a, ha, hz⟩ => by
        rw [SetLike.mem_coe, Subgroup.mem_comap, ← hz, keepGen_of_notMem ha]
        exact N.one_mem
    have h4 : π.ker ≤ N.comap (keepGen e) := by
      rw [hker]
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨i, rfl⟩
      exact Subgroup.subset_normalClosure ⟨i, rfl⟩
    have h5 : v * (v⁻¹ * w) ∈ N.comap (keepGen e) := Subgroup.mul_mem _ (h3 hv) (h4 h2)
    rwa [mul_inv_cancel_left, Subgroup.mem_comap, hwu] at h5
  · rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, ← MonoidHom.comp_apply, hcomp, MonoidHom.comp_apply]
    have h : r i ∈ π.ker := by
      rw [hker]
      exact Subgroup.subset_normalClosure ⟨i, rfl⟩
    rw [MonoidHom.mem_ker.1 h, map_one]

/-- **The free differential of an image** under `keepGen` is that of the word, read along the
composite, with the other columns left out. -/
theorem multiRow_keepGen [DecidableEq α] [DecidableEq β] [Fintype α] {A : Type*} [AddCommGroup A]
    {e : β → α} (he : Function.Injective e) (χ : FreeGroup β →* Multiplicative A)
    (w : FreeGroup α) (b : β) :
    multiRow χ (keepGen e w) b = multiRow (χ.comp (keepGen e)) w (e b) := by
  have h := multiCrossedHom_eq_sum_multiRow (χ.comp (keepGen e))
    (fun u => multiRow χ (keepGen e u))
    (fun u v => by rw [map_mul, multiRow_mul]; rfl) w
  rw [h, Finset.sum_apply, Finset.sum_eq_single (e b)]
  · rw [Pi.smul_apply, keepGen_of_apply he, multiRow_of, Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro a _ ha
    by_cases hr : a ∈ Set.range e
    · obtain ⟨b', rfl⟩ := hr
      rw [Pi.smul_apply, keepGen_of_apply he, multiRow_of,
        Pi.single_eq_of_ne (fun h' => ha (by rw [h'])), smul_zero]
    · rw [Pi.smul_apply, keepGen_of_notMem hr, multiRow_one, Pi.zero_apply, smul_zero]
  · intro hb
    exact absurd (Finset.mem_univ _) hb

end FurtherProofs.RationalSurgery.Alexander
