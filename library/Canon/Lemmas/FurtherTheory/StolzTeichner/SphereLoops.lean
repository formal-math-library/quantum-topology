import Canon.FurtherTheory.StolzTeichner.HomotopyRing
import Canon.Lemmas.FurtherTheory.StolzTeichner.SphereGroups

/-!
# Classes of loops in the homotopy ring

The class of a loop in `π₀A` depends only on its homotopy class, the constant loop has the class
`0`, and maps of ring spectra act on loops. Two elements are classes of loops at one level. A loop
in a sphere of larger dimension is homotopic to the constant one.
-/

namespace FurtherTheory

open CategoryTheory FurtherNotions

namespace HomotopyRing

variable {A B : CommutativeRingSpectrum} {d n : ℕ} (h : d = n) (hn : 2 ≤ n)

theorem ofLoop_eq_of_homotopic {p q : GenLoop (Fin d) (A.obj.X n) (A.obj.base n)}
    (hpq : GenLoop.Homotopic p q) : ofLoop h hn p = ofLoop h hn q :=
  congrArg
    (fun x => Additive.ofMul ((underlyingSpectrum.obj A).homotopyGroupOf 0 (n - 2) (cast _ x)))
    (Quotient.sound hpq)

theorem ofLoop_const : ofLoop (A := A) h hn GenLoop.const = 0 := by
  subst h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (ofLoop_eq j _).trans (congrArg Additive.ofMul (map_one _))

theorem map_ofLoop (φ : A ⟶ B) (p : GenLoop (Fin d) (A.obj.X n) (A.obj.base n)) :
    homotopyRing.map φ (ofLoop h hn p) = ofLoop h hn ((underlyingSpectrum.map φ).mapLoop n p) := by
  subst h
  exact mapHom_mk φ ⟨⟨d, hn⟩, p⟩

theorem mk_eq_mk_iff {p q : Loop A} :
    mk p = mk q ↔ loopClass (X := A.obj.toMatrixGroupSpectrum) p.1.2 p.2 =
      loopClass (X := A.obj.toMatrixGroupSpectrum) q.1.2 q.2 :=
  (homotopyGroupEquiv A 0).injective.eq_iff.symm.trans
    (Eq.congr (homotopyGroupEquiv_ofLoop p.1.2 p.2) (homotopyGroupEquiv_ofLoop q.1.2 q.2))

/-- Two elements of `π₀A` are the classes of loops at one level. -/
theorem exists_mk_pair (x y : HomotopyRing A) :
    ∃ (n : ℕ) (hn : 2 ≤ n) (p q : GenLoop (Fin n) (A.obj.X n) (A.obj.base n)),
      mk ⟨⟨n, hn⟩, p⟩ = x ∧ mk ⟨⟨n, hn⟩, q⟩ = y := by
  obtain ⟨n, hn, p, q, hp, hq⟩ := exists_loopClass_pair (X := A.obj.toMatrixGroupSpectrum)
    (homotopyGroupEquiv A 0 x) (homotopyGroupEquiv A 0 y)
  exact ⟨n, hn, p, q,
    (homotopyGroupEquiv A 0).injective ((homotopyGroupEquiv_ofLoop hn p).trans hp),
    (homotopyGroupEquiv A 0).injective ((homotopyGroupEquiv_ofLoop hn q).trans hq)⟩

end HomotopyRing

/-- The sphere `Sᵏ` has no homotopy in degrees below `k`. -/
theorem subsingleton_homotopyGroup_sphere {i k : ℕ} (h : i < k) :
    Subsingleton (HomotopyGroup (Fin i) (sphereRing.obj.X k) (sphereRing.obj.base k)) := by
  have hk : 0 < k := by omega
  have : T2Space (sphereRing.obj.X k) := SphereRing.fundamentalLoops.t2Space k hk
  let q : GenLoop (Fin k) (sphereRing.obj.X k) (sphereRing.obj.base k) :=
    SphereRing.fundamentalLoops.loop k
  have hs : Function.Surjective q := SphereRing.fundamentalLoops.surjective k hk
  obtain rfl | hi := i.eq_zero_or_pos
  · have key (p : GenLoop (Fin 0) (sphereRing.obj.X k) (sphereRing.obj.base k)) :
        GenLoop.Homotopic GenLoop.const p := by
      obtain ⟨u, hu⟩ := hs (p default)
      refine ⟨⟨⟨⟨fun z => q fun i => z.1 * u i, ?_⟩, fun t => ?_, fun t => ?_⟩, fun _ _ h => ?_⟩⟩
      · exact q.1.continuous.comp (continuous_pi fun i => continuous_fst.mul continuous_const)
      · exact q.2 _ ⟨⟨0, hk⟩, Or.inl (zero_mul _)⟩
      · refine (congrArg q (funext fun i => one_mul _)).trans (hu.trans ?_)
        exact congrArg p (Subsingleton.elim _ _)
      · exact h.elim fun i _ => i.elim0
    refine ⟨fun x y => ?_⟩
    induction x, y using Quotient.inductionOn₂ with
    | _ p p' => exact Quotient.sound ((key p).symm.trans (key p'))
  · exact HomotopyGroup.subsingleton_of_collapse hi h q hs
      (SphereRing.fundamentalLoops.eq_of_loop_eq k)

end FurtherTheory
