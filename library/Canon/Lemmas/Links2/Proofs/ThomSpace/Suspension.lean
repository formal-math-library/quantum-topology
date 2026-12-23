import Canon.CobordismProgram.InfiniteLoop
import Canon.CobordismProgram.MadsenTillmann
import Canon.CobordismProgram.ThomZoom.Proofs.ThomStabilise

/-!
# The structure maps of the Madsen–Tillmann spectrum

The proofs work with the Thom spaces `T(N)` of the normal planes of the `θ`-planes of `ℝ^N`.
Together with the suspensions `T(N) → T(N + 1)` they form a spectrum. The official Madsen–Tillmann
spectrum of `θ` lies in it, with the restricted structure maps. The suspension of loops that the
proofs use is the official one of this spectrum, along which the infinite loop space is formed.

## Main definitions

* `Published2.Links.ThomSpace.planesSpectrum`: the spectrum of the Thom spaces `T(N)`.
* `Published2.Links.ThomSpace.stageHom`: the official spectrum inside it.
* `Published2.Links.ThomSpace.loopsHom`: the singular set of a loop space as families of loops.

## Main results

* `Published2.Links.ThomSpace.stageHom_structMap`: the structure maps agree.
* `Published2.Links.ThomSpace.loopStageSucc_loopsHom`: the suspensions of loops agree.
-/

noncomputable section

open CategoryTheory CobordismProgram CobordismProgram.Submanifolds CobordismProgram.MadsenTillmann
open scoped unitInterval Topology Topology.Homotopy

namespace Published2.Links.ThomSpace

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The Thom spaces of the normal planes of the `θ`-planes of `ℝ^N`, with their suspensions as
structure maps, are a spectrum. -/
def planesSpectrum : SequentialSpectrum.{0} where
  space N := ThomPlanes (euclideanPlaneMap θ N)
  base _ := thomBase _
  structMap N := ⟨thomRaise θ N, continuous_thomRaise θ N⟩
  structMap_zero N := thomRaise_of_end θ N (.inl rfl)
  structMap_one N := thomRaise_of_end θ N (.inr rfl)
  structMap_base N := thomRaise_base θ N

/-- The official Madsen–Tillmann spectrum maps to the spectrum of the Thom spaces of the normal
planes: a point over `ℝ^N` goes to its plane, and a vector to itself. -/
def stageHom : madsenTillmann θ ⟶ planesSpectrum θ where
  app N := stageThom θ N
  app_base _ := rfl
  app_structMap N := stageThom_structFun θ N

/-- The spaces of the official spectrum map injectively. -/
theorem stageHom_injective (N : ℕ) : Function.Injective ((stageHom θ).app N) := by
  have hkey (z : MadsenTillmann.ThomSpace θ N) : z = .base θ N ∨
      ∃ p : Disc θ N, z = .mk θ p ∧
        thomKey _ (stageThom θ N z) = some (stageNormalDisc θ N p).1 := by
    obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
    · rcases p.2.2.2.lt_or_eq with h | h
      · exact .inr ⟨p, rfl, (thomKey_thomMk _ _).trans (if_pos h)⟩
      · exact .inl (ThomSpace.mk_eq_base θ h)
    · exact .inl rfl
  intro z w h
  have h' : thomKey _ (stageThom θ N z) = thomKey _ (stageThom θ N w) := congrArg _ h
  rcases hkey z with rfl | ⟨p, rfl, hp⟩ <;> rcases hkey w with rfl | ⟨q, rfl, hq⟩
  · rfl
  · exact absurd (h'.trans hq) (by simp [stageThom_base, thomKey_base])
  · exact absurd (h'.symm.trans hp) (by simp [stageThom_base, thomKey_base])
  · have e := Option.some.inj (hp.symm.trans (h'.trans hq))
    have e₁ : p.1.1 = q.1.1 := congrArg (fun y => y.1.1.1) e
    have e₂ : p.1.2 = q.1.2 := congrArg (fun y => y.2) e
    exact congrArg _ (Subtype.ext (Prod.ext e₁ e₂))

/-- **The suspension of the Thom spaces of the normal planes restricts to the structure map of the
official Madsen–Tillmann spectrum** on the spaces of that spectrum. -/
theorem stageHom_structMap (N : ℕ) (t : I) (z : (madsenTillmann θ).space N) :
    thomRaise θ N (t, (stageHom θ).app N z) =
      (stageHom θ).app (N + 1) ((madsenTillmann θ).structMap N (t, z)) :=
  ((stageHom θ).app_structMap N t z).symm

section Loops

variable (T : Type) [TopologicalSpace T] (t : T) (q : ℕ)

/-- A singular simplex of the space of `q`-fold loops, read as a family of loops. -/
def loopsHom : TopCat.toSSet.obj (TopCat.of (Ω^ (Fin q) T t)) ⟶
    ((continuousClass T).loops q t).space :=
  (continuousClass T).singularLoopsHom q id rfl fun f => f.continuous

/-- The families of loops of the proofs are the singular simplices of the loop space. -/
instance : IsIso (loopsHom T t q) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun L => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro x y h
    refine ((TopCat.of (Ω^ (Fin q) T t)).toSSetObjEquiv L).injective ?_
    ext s u
    exact congrFun (congrFun (congrArg Subtype.val h) s) u
  · rintro ⟨v, hv, hb⟩
    let c := ContinuousMap.curry (⟨_, hv⟩ : C(_ × (Fin q → I), T))
    let g : C(_, Ω^ (Fin q) T t) := ⟨fun s => ⟨c s, hb s⟩, c.continuous.subtype_mk _⟩
    refine ⟨((TopCat.of (Ω^ (Fin q) T t)).toSSetObjEquiv L).symm g, Subtype.ext ?_⟩
    exact congrArg (fun (f : C(_, Ω^ (Fin q) T t)) s u => f s u) (Equiv.apply_symm_apply _ g)

variable {T t q}

/-- **The suspension of loops of the Thom spaces of the normal planes is the official one**, the
map `Ω^q E_{j + q} → Ω^{q + 1} E_{j + q + 1}` of the sequence whose colimit is the infinite loop
space of the spectrum of these Thom spaces, shifted by `j`. -/
theorem loopStageSucc_loopsHom (j q : ℕ) :
    TopCat.toSSet.map (loopStageSucc (spectrumShift (planesSpectrum θ) j) q) ≫
        loopsHom (ThomPlanes (euclideanPlaneMap θ (j + (q + 1)))) (thomBase _) (q + 1) =
      loopsHom (ThomPlanes (euclideanPlaneMap θ (j + q))) (thomBase _) q ≫
        thomSuspendHom θ (j + q) q :=
  rfl

end Loops

end Published2.Links.ThomSpace
