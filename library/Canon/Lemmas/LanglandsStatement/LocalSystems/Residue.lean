import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Derivation.Basic

/-!
# The residue of a connection with a pole of order one

Let `t` be an equation of a point on a curve over a test algebra, `D` a derivation, and `M` a
module on which `t` is injective. A connection with a pole of order one is an additive `L`,
standing for `t` times the connection, with `L (r • m) = (t * D r) • m + r • L m`. It induces a
linear endomorphism of the fibre `M ⧸ t M`, its residue, which vanishes iff `L` is `t` times a
connection, then a unique one. Thus the stack of local systems is the zero locus of the residue
on the stack of connections with a pole of order one at a point: this is its presentation as a
global complete intersection.
-/

namespace Canon.LanglandsStatement.LocalSystems

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {M : Type*} [AddCommGroup M]
  [Module R M] {D : Derivation k R R} {t : R} {L : M →+ M}

/-- The residue: the linear endomorphism of the fibre induced by a connection with a pole of
order one. -/
def residue (hL : ∀ (r : R) (m : M), L (r • m) = (t * D r) • m + r • L m) :
    M ⧸ LinearMap.range (LinearMap.lsmul R M t) →ₗ[R]
      M ⧸ LinearMap.range (LinearMap.lsmul R M t) :=
  Submodule.liftQ _
    { toFun := fun m => Submodule.Quotient.mk (L m)
      map_add' := fun m m' => by rw [map_add]; rfl
      map_smul' := fun r m => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, hL]
        exact ⟨D r • m, by simp [mul_smul, smul_comm t (D r) m]⟩ }
    (by
      rintro _ ⟨n, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨D t • n + L n, by
        simp [hL, mul_smul, smul_add]⟩)

/-- The residue sends the class of `m` to that of `L m`. -/
@[simp]
theorem residue_mk (hL : ∀ (r : R) (m : M), L (r • m) = (t * D r) • m + r • L m) (m : M) :
    residue hL (Submodule.Quotient.mk m) = Submodule.Quotient.mk (L m) :=
  rfl

/-- The residue vanishes iff `L` is `t` times a connection, which is then unique. -/
theorem residue_eq_zero_iff (ht : ∀ m : M, t • m = 0 → m = 0)
    (hL : ∀ (r : R) (m : M), L (r • m) = (t * D r) • m + r • L m) :
    residue hL = 0 ↔ ∃! conn : M →+ M,
      (∀ (r : R) (m : M), conn (r • m) = D r • m + r • conn m) ∧ ∀ m, t • conn m = L m := by
  have hinj : Function.Injective fun m : M => t • m := fun m m' h =>
    sub_eq_zero.1 (ht _ (by rw [smul_sub, sub_eq_zero]; exact h))
  constructor
  · intro h
    have hmem : ∀ m, ∃ n, t • n = L m := fun m => by
      have := LinearMap.congr_fun h (Submodule.Quotient.mk m)
      rwa [residue_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at this
    choose f hf using hmem
    let conn : M →+ M := AddMonoidHom.mk' f fun m m' => hinj <| by
      simp only [smul_add, hf, map_add]
    refine ⟨conn, ⟨fun r m => hinj ?_, hf⟩, fun conn' h' =>
      AddMonoidHom.ext fun m => hinj ((h'.2 m).trans (hf m).symm)⟩
    change t • f (r • m) = t • (D r • m + r • f m)
    rw [hf, hL, smul_add, smul_comm t r (f m), hf, mul_smul]
  · rintro ⟨conn, ⟨-, hconn⟩, -⟩
    refine Submodule.linearMap_qext _ (LinearMap.ext fun m => ?_)
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨conn m, hconn m⟩

/-- Every connection gives a connection with a pole of order one and zero residue. -/
theorem residue_smul_eq_zero {conn : M →+ M}
    (hL : ∀ (r : R) (m : M), L (r • m) = (t * D r) • m + r • L m)
    (h : ∀ m, t • conn m = L m) : residue hL = 0 :=
  Submodule.linearMap_qext _ (LinearMap.ext fun m =>
    (Submodule.Quotient.mk_eq_zero _).2 ⟨conn m, h m⟩)

end Canon.LanglandsStatement.LocalSystems
