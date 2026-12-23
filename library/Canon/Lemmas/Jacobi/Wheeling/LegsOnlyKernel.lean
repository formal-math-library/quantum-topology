import Canon.Lemmas.Jacobi.Wheeling.LegsOnly
import Canon.Lemmas.Jacobi.Wheeling.Kernel
import Canon.Lemmas.Jacobi.Wheeling.DoublingKernel
import Canon.Lemmas.Jacobi.Wheeling.SiteEmb

/-!
# Where the legs of the kernel and of embedded diagrams lie

The kernel `Ω(x) · exp X` has legs at the strand and at `x` only, a diagram read along an
injection of sites has legs in the image only, and the doubling of `x` into `x` and `y` keeps the
diagrams without legs at `x` and puts the legs of `x` at `x` or `y`.

## Main statements

* `Jacobi.TangleSpace.component_kernel_mem_legsOnly`, `Jacobi.TangleSpace.embedSites_mem_legsOnly`.
* `Jacobi.TangleSpace.doubling_mem_legsOnly`, `Jacobi.TangleSpace.doubling_eq_self_of_mem_legsOnly`.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram GradedCompletion

section sites

variable {k : Type*} [CommRing k] {S T : Type} {κT : T → SiteKind} {κ : S → SiteKind}
  {e : T → S} {r : S → Option T}

/-- A diagram read along an injection of sites has legs in the image of its sites only. -/
theorem embedSites_mem_legsOnly (h : Function.IsPartialInv e r) (he : ∀ t, κ (e t) = κT t)
    {A : Set T} {f : TangleSpace k κT} (hf : f ∈ legsOnly k κT A) :
    embedSites k κT κ h he f ∈ legsOnly k κ (e '' A) := by
  refine map_mem_of_mem_legSpan (embedSites k κT κ h he) (legsOnly k κ (e '' A)) (fun D hD => ?_)
    hf
  rw [embedSites_of]
  refine of_mem_legsOnly fun c hc => ?_
  cases hr : r c with
  | none => exact congrArg List.length (D.embedSites_legs_of_eq_none h hr)
  | some t =>
    obtain rfl := (h t c).mp hr
    rw [embedSites_numLegs_apply]
    exact hD t fun ht => hc ⟨t, ht, rfl⟩

variable [DecidableEq S] {x y : S} (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)

/-- The doubling of `x` into `x` and `y` puts the legs at the same sites or at `y`. -/
theorem doubling_mem_legsOnly {A : Set S} {f : TangleSpace k κ} (hf : f ∈ legsOnly k κ A) :
    doubling κ x y hx hy f ∈ legsOnly k κ (insert y A) := by
  refine map_mem_of_mem_legSpan (doubling κ x y hx hy) (legsOnly k κ (insert y A))
    (fun D hD => ?_) hf
  rw [doubling_of]
  refine Submodule.sum_mem _ fun T _ => of_mem_legsOnly fun c hc => ?_
  refine List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr fun l hl => ?_)
  rcases (D.mem_recolourLegs x y T c l).mp hl with ⟨hl', -⟩ | ⟨rfl, -⟩
  · rw [List.length_eq_zero_iff.mp (hD c fun h => hc (Set.mem_insert_of_mem _ h))] at hl'
    exact List.not_mem_nil hl'
  · exact hc (Set.mem_insert c A)

/-- The doubling of `x` fixes the diagrams without legs at `x`. -/
theorem doubling_eq_self_of_mem_legsOnly {A : Set S} {f : TangleSpace k κ}
    (hf : f ∈ legsOnly k κ A) (hxA : x ∉ A) : doubling κ x y hx hy f = f := by
  refine sub_eq_zero.mp ((Submodule.mem_bot k).mp
    (map_mem_of_mem_legSpan (doubling κ x y hx hy - LinearMap.id) ⊥ (fun D hD => ?_) hf))
  rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.id_apply,
    doubling_of_of_legs_eq_nil κ x y hx hy (List.length_eq_zero_iff.mp (hD x hxA)), sub_self]

end sites

section kernel

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {κ : S → SiteKind}
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

omit [CharZero k] hκ in
/-- Parallel struts have legs at their two sites only. -/
theorem of_struts_mem_legsOnly {z x : S} (hzx : z ≠ x) (n : ℕ) :
    of k κ (struts z x hzx n) ∈ legsOnly k κ {z, x} :=
  of_mem_legsOnly fun _ hc => congrArg List.length
    (struts_legs_of_ne z x hzx n (fun h => hc (Set.mem_insert_iff.mpr (Or.inl h)))
      fun h => hc (Set.mem_insert_iff.mpr (Or.inr h)))

/-- An open diagram placed at a plain colour has legs at this colour only. -/
theorem colourHom_mem_legsOnly {x : S} (hx : κ x = SiteKind.asterisk) (c : OpenSpace k) :
    colourHom k κ x hx c ∈ legsOnly k κ {x} := by
  induction c using induction_on with
  | h0 => rw [map_zero]; exact Submodule.zero_mem _
  | hof C =>
    rw [colourHom_apply, stack_one_def, union_of_of]
    refine of_mem_legsOnly fun u hu => List.length_eq_zero_iff.mpr ?_
    change (if u = x then (C.legs ()).map (Sum.inl : C.L → C.L ⊕ Empty) else []) ++
      (([] : List Empty).map (Sum.inr : Empty → C.L ⊕ Empty)) = []
    rw [if_neg (fun h : u = x => hu h)]
    rfl
  | hadd c d hc hd => rw [map_add]; exact Submodule.add_mem _ hc hd
  | hsmul r c hc => rw [map_smul]; exact Submodule.smul_mem _ r hc

/-- The terms of the kernel have legs at the strand and at the colour only. -/
theorem component_kernel_mem_legsOnly {z x : S} (hzx : z ≠ x) (hx : κ x = SiteKind.asterisk)
    (d : ℕ) : component (degreePart k κ) d (kernel k κ z x hzx hx) ∈ legsOnly k κ {z, x} := by
  rw [component_kernel]
  refine Submodule.sum_mem _ fun p _ => mul_mem_legsOnly ?_ ?_
  · exact legsOnly_mono (by simp) (colourHom_mem_legsOnly hx _)
  · exact Submodule.smul_mem _ _ (of_struts_mem_legsOnly hzx _)

end kernel

end TangleSpace

end Jacobi

end
