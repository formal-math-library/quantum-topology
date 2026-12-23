/-
Twisted K-theory by bundles of finite rank and by Fredholm operators.
-/
import Canon.Lemmas.KTheory.GradedKaroubi
import Canon.Lemmas.FurtherNotions.FredholmK.Kernel

/-!
# Bundles of finite rank and Fredholm families

Over a compact Hausdorff space, if no element of the group is odd, twisted equivariant K-theory by
bundles of finite rank and by families of Fredholm operators agree: a bundle has the class of the
families of which it is the kernel.

## Main results

* `FurtherNotions.FredholmK.existsUnique_addEquiv_moduleClasses`: the isomorphism of the two groups.
-/

open KTheory

namespace FurtherNotions

/-- **Twisted K-theory by bundles of finite rank is that by Fredholm operators** if no element of
the group is odd: exactly one isomorphism sends each graded twisted bundle to the class of the
families of which it is the kernel. -/
theorem FredholmK.existsUnique_addEquiv_moduleClasses {τ : EquivariantTwist}
    (hc : τ.paritySign = 1) [CompactSpace τ.space] [T2Space τ.space] [τ.kernel.FiniteIndex] :
    ∃! Ψ : ModuleClasses τ ≃+ FredholmK τ,
      ∀ (P : TwistedFredholm τ) (E : GradedTwistedBundle τ (.trivial τ)), P.HasKernel E →
        Ψ (.mk E) = .mk P := by
  let +nondep : Fintype (τ.sym ⧸ τ.kernel) := Fintype.ofFinite _
  obtain ⟨e, he⟩ := GradedTwistedBundle.exists_addEquiv_karoubiK hc
  obtain ⟨Ψ, -, hΨ⟩ := KaroubiK.exists_addEquiv_ofGraded τ
  refine ⟨e.trans Ψ, fun P E h => (congrArg Ψ (he E)).trans ((hΨ E).2 P h), fun Ψ' hΨ' => ?_⟩
  refine AddEquiv.ext fun a => DFunLike.congr_fun (ModuleClasses.hom_ext
    (f := Ψ'.toAddMonoidHom) (g := (e.trans Ψ).toAddMonoidHom) fun E => ?_) a
  obtain ⟨P, hP⟩ := (hΨ E).1
  exact (hΨ' P E hP).trans ((congrArg Ψ (he E)).trans ((hΨ E).2 P hP)).symm

end FurtherNotions
