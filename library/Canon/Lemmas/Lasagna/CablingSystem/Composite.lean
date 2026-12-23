/-
The arrows of a cabling directed system are composites of annulus maps.
-/
import Canon.Lasagna.CablingSystem
import Canon.Lemmas.Lasagna.CabledHomology.Multiplicity

/-!
# Composites of annulus maps

The arrows of a cabling directed system are determined by the generating ones: an arrow between any
two cables is a composite of symmetrised maps of dotted annuli.  This file names the generating
maps and their composites, so that lemmas can be proved by induction.

## Main definitions and results

* `Lasagna.IsAnnulusMap i f`: `f` is the symmetrised map of a dotted annulus.
* `Lasagna.IsAnnulusComposite f`: `f` is a composite of such maps.
* `Lasagna.CablingSystem.isAnnulusComposite_map`: the arrows of a system are composites.
* `Lasagna.nonempty_unique_cablingSystem`: where composites are determined by their ends, there is
  exactly one system.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {A : Theory.{v} R N} {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The linear map `f` is the symmetrised map of a dotted annulus born along the `i`-th
component: it carries the class of each homogeneous label to that of its image. -/
def IsAnnulusMap (i : Fin m)
    (f : SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T (addPair k i)) : Prop :=
  ∃ (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i))) (x : A.space roundUnknot (0, (N : ℤ) - 1)),
    A.IsDot x ∧ E.IsDottedAnnulus T i ∧
    letI := optionOrder Unit
    ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
      f (SymmetrizedCable.mk A T k (DirectSum.of (fun p => A.space (cable T k) p) d v)) =
        SymmetrizedCable.mk A T (addPair k i)
          (DirectSum.of (fun p => A.space (cable T (addPair k i)) p)
            (E.surface.degree N fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
            (A.evaluate E (fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
              fun b => match b with
              | none => x
              | some () => v))

/-- The identities of the symmetrised groups and the composites of maps of dotted annuli. -/
inductive IsAnnulusComposite : ∀ {k k' : (Fin m → ℕ) × (Fin m → ℕ)},
    (SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T k') → Prop
  | refl (l : (Fin m → ℕ) × (Fin m → ℕ)) :
      IsAnnulusComposite (LinearMap.id : SymmetrizedCable A T l →ₗ[R] SymmetrizedCable A T l)
  | annulus {l l'} {i : Fin m} {f : SymmetrizedCable A T l →ₗ[R] SymmetrizedCable A T l'}
      {g : SymmetrizedCable A T l' →ₗ[R] SymmetrizedCable A T (addPair l' i)} :
      IsAnnulusComposite f → IsAnnulusMap i g → IsAnnulusComposite (g.comp f)

/-- The map of a dotted annulus on a homogeneous label. -/
theorem annulusMap_of {i : Fin m}
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i))) (x : A.space roundUnknot (0, (N : ℤ) - 1)) (d : ℤ × ℤ)
    (v : A.space (cable T k) d) :
    letI := optionOrder Unit
    annulusMap E x (DirectSum.of (fun p => A.space (cable T k) p) d v) =
      DirectSum.of (fun p => A.space (cable T (addPair k i)) p)
        (E.surface.degree N fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
        (A.evaluate E (fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
          fun b => match b with
          | none => x
          | some () => v) := by
  let := optionOrder Unit
  rw [annulusMap, ← DirectSum.lof_eq_of R]
  refine (DirectSum.toModule_lof (M := fun p => A.space (cable T k) p) R d v).trans ?_
  refine congrArg (fun w => DirectSum.of (fun p => A.space (cable T (addPair k i)) p) _
      (A.evaluate E (fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d) w))
    (funext fun b => ?_)
  rcases b with _ | ⟨⟩
  · exact Function.update_of_ne (by simp) _ _
  · exact Function.update_self _ _ _

/-- The maps of dotted annuli are the symmetrisations of the linear maps that respect the braid
cobordisms. -/
theorem isAnnulusMap_iff {i : Fin m}
    {f : SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T (addPair k i)} :
    IsAnnulusMap i f ↔
      ∃ (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
          (cable T (addPair k i))) (x : A.space roundUnknot (0, (N : ℤ) - 1)) (hf : _),
        A.IsDot x ∧ E.IsDottedAnnulus T i ∧ f = SymmetrizedCable.map (annulusMap E x) hf := by
  refine exists_congr fun E => exists_congr fun x => ⟨fun ⟨hx, hE, h⟩ => ?_, fun ⟨hf, hx, hE, h⟩ =>
    ⟨hx, hE, fun d v => ?_⟩⟩
  · have e : f ∘ₗ SymmetrizedCable.mk A T k =
        SymmetrizedCable.mk A T (addPair k i) ∘ₗ annulusMap E x := by
      refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of]
      rw [annulusMap_of]
      exact h d v
    refine ⟨fun r hr => ?_, hx, hE, Submodule.linearMap_qext _ e⟩
    have h0 : SymmetrizedCable.mk A T k r = 0 := (Submodule.Quotient.mk_eq_zero _).2 hr
    have h1 := LinearMap.congr_fun e r
    rw [LinearMap.comp_apply, h0, map_zero] at h1
    exact Submodule.mem_comap.2 ((Submodule.Quotient.mk_eq_zero _).1 h1.symm)
  · rw [h, ← annulusMap_of]
    rfl

variable {α : Fin m → ℤ}

/-- **The arrows of a cabling directed system are composites of annulus maps.** -/
theorem CablingSystem.isAnnulusComposite_map (S : CablingSystem A T α) {c c' : Multiplicity α}
    (h : c ≤ c') : IsAnnulusComposite (S.map c c' h) := by
  refine Multiplicity.induction_addPair (P := fun c' h => IsAnnulusComposite (S.map c c' h)) ?_
    (fun b i h hb => ?_) h
  · rw [show S.map c c le_rfl = LinearMap.id from LinearMap.ext fun v => S.directed.map_self v]
    exact .refl _
  · rw [show S.map c (b.addPair i) (h.trans (b.le_addPair i)) =
        S.map b (b.addPair i) (b.le_addPair i) ∘ₗ S.map c b h from
      LinearMap.ext fun v => (S.directed.map_map h (b.le_addPair i) v).symm]
    obtain ⟨E, x, hf, hx, hE, e⟩ := S.exists_annulus b i (b.le_addPair i)
    exact hb.annulus (isAnnulusMap_iff.2 ⟨E, x, hf, hx, hE, e⟩)

/-- Composites of composites. -/
theorem IsAnnulusComposite.comp {k k' k'' : (Fin m → ℕ) × (Fin m → ℕ)}
    {f : SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T k'}
    {g : SymmetrizedCable A T k' →ₗ[R] SymmetrizedCable A T k''}
    (hg : IsAnnulusComposite g) (hf : IsAnnulusComposite f) : IsAnnulusComposite (g.comp f) := by
  induction hg with
  | refl => simpa using hf
  | annulus _ hh ih => exact ih.annulus hh

/-- **The cabling directed system exists and is unique** where dotted annuli have symmetrised maps
and composites of these are determined by their ends. -/
theorem nonempty_unique_cablingSystem (hex : ∀ k i,
      ∃ g : SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T (addPair k i), IsAnnulusMap i g)
    (huniq : ∀ k k' (f g : SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T k'),
      IsAnnulusComposite f → IsAnnulusComposite g → f = g) (α : Fin m → ℤ) :
    Nonempty (Unique (CablingSystem A T α)) := by
  have key : ∀ (c c' : Multiplicity α) (_ : c ≤ c'),
      ∃ f : SymmetrizedCable A T c.1 →ₗ[R] SymmetrizedCable A T c'.1, IsAnnulusComposite f :=
    fun c c' h => Multiplicity.induction_addPair (P := fun c' _ =>
        ∃ f : SymmetrizedCable A T c.1 →ₗ[R] SymmetrizedCable A T c'.1, IsAnnulusComposite f)
      ⟨_, .refl _⟩ (fun b i _ ⟨_, hf⟩ => ⟨_, hf.annulus (hex b.1 i).choose_spec⟩) h
  choose φ hφ using key
  have hsys : DirectedSystem _ fun c c' h => φ c c' h :=
    ⟨fun c v => LinearMap.congr_fun (huniq _ _ _ _ (hφ c c le_rfl) (.refl c.1)) v,
      fun c'' c' c h h' v => LinearMap.congr_fun
        (huniq _ _ _ _ ((hφ c' c'' h').comp (hφ c c' h)) (hφ c c'' (h.trans h'))) v⟩
  refine ⟨⟨⟨⟨φ, hsys, fun c i h => ?_⟩⟩, fun ⟨φ', hs, ha⟩ => ?_⟩⟩
  · obtain ⟨g, hg⟩ := hex c.1 i
    have e : g = φ c (c.addPair i) h :=
      huniq _ _ _ _ ((IsAnnulusComposite.refl c.1).annulus hg) (hφ c (c.addPair i) h)
    exact isAnnulusMap_iff.1 (e ▸ hg)
  · obtain rfl : φ' = φ := funext fun c => funext fun c' => funext fun h =>
      huniq _ _ _ _ (CablingSystem.isAnnulusComposite_map ⟨φ', hs, ha⟩ h) (hφ c c' h)
    rfl

end Lasagna

end
