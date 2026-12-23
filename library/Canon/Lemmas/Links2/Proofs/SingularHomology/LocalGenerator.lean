import Canon.Bridge.Proofs.AlgebraicTopology.RelativeChainOther
import Canon.Lemmas.SingularHomology.DetectionGenerator
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.PairTransfer
import Canon.TopManifold.LocalOrientation

/-!
# Local generators and local orientations

A local generator (`Canon.IsLocalGenerator`) of a pair `(X, B)` at a point `x` is a chain on maps
of the standard simplex: a cycle modulo the chains missing `x` and those in `B`, of which every
such cycle is a unique multiple up to null chains.  A local orientation
(`TopManifold.LocalOrientation`) is a generator of the local homology module `H_n(X | x; R)`.
They agree at every point outside `B` that has a chart in the dimension of the chain, over every
commutative ring: a chain is a local generator exactly when it is a cycle whose class is a local
orientation, and every local orientation is such a class.  At a point of `B`, for instance on the
boundary, a local generator speaks of the pair and has no local orientation beside it.

* `Published2.Links.LocalGenerator.isLocalGenerator_iff_bijective`: on any space the local
  generators outside `B` are the cycles whose class is a free generator.
* `Published2.Links.LocalGenerator.isLocalGenerator_iff`,
  `Published2.Links.LocalGenerator.exists_isLocalGenerator`: the comparison on manifolds.
-/

noncomputable section

namespace Published2.Links.LocalGenerator

open AlgebraicTopology Canon Set TopManifold

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {B : Set X} {x : X} {n : ℕ}

/-- The class in the local homology module `H_n(X | x; R)` of a chain on maps of the standard
simplex. -/
def localClass (x : X) (c : TwistedChains X R n) : homologyAlong R ({x} : Set X) n :=
  cycleClass R (relativeChainComplex R univ {x}ᶜ (subset_univ _)) n
    (relativeChainOfOther R {x}ᶜ n c)

/-- At a point outside `B` the chains that vanish at the point are those missing it. -/
theorem awayChains_eq (hx : x ∉ B) : awayChains R B {x} n = twistedWithin R {x}ᶜ n :=
  sup_eq_left.2 (twistedWithin_mono (subset_compl_singleton_iff.2 hx))

/-- The cycles at a point are the relative cycles. -/
theorem isRelCycle_iff (hx : x ∉ B) (c : TwistedChains X R (n + 1)) :
    IsRelCycle B {x} c ↔ IsCycle R (relativeChainComplex R univ {x}ᶜ (subset_univ _)) (n + 1)
      (relativeChainOfOther R {x}ᶜ (n + 1) c) := by
  rw [isCycle_relativeChainOfOther_iff, IsRelCycle, awayChains_eq hx]

/-- Every class of the local homology module is the class of a cycle at the point. -/
theorem exists_localClass_eq (hx : x ∉ B) (μ : homologyAlong R ({x} : Set X) (n + 1)) :
    ∃ c : TwistedChains X R (n + 1), IsRelCycle B {x} c ∧ localClass x c = μ := by
  obtain ⟨y, hy, rfl⟩ := exists_cycleClass R (n + 1) μ
  obtain ⟨c, rfl⟩ := relativeChainOfOther_surjective R {x}ᶜ y
  exact ⟨c, (isRelCycle_iff hx c).2 hy, rfl⟩

/-- Two cycles at a point have one class exactly when they differ by a null chain. -/
theorem localClass_eq_iff (hx : x ∉ B) {c d : TwistedChains X R (n + 1)}
    (hc : IsRelCycle B {x} c) (hd : IsRelCycle B {x} d) :
    localClass x c = localClass x d ↔ IsRelNull B {x} (c - d) := by
  rw [IsRelNull, awayChains_eq hx]
  exact cycleClass_relativeChainOfOther_eq_iff R {x}ᶜ
    ((isRelCycle_iff hx c).1 hc) ((isRelCycle_iff hx d).1 hd)

/-- Multiples of cycles at a point are cycles. -/
theorem isRelCycle_smul (a : R) {c : TwistedChains X R (n + 1)} (hc : IsRelCycle B {x} c) :
    IsRelCycle B {x} (a • c) := by
  rw [IsRelCycle, map_smul]
  exact Submodule.smul_mem _ a hc

/-- The class of a multiple of a cycle. -/
theorem localClass_smul (hx : x ∉ B) (a : R) {c : TwistedChains X R (n + 1)}
    (hc : IsRelCycle B {x} c) : localClass x (a • c) = a • localClass x c :=
  (congrArg (cycleClass R _ (n + 1)) (map_smul _ a c)).trans
    (cycleClass_smul R (n + 1) a _ ((isRelCycle_iff hx c).1 hc))

/-- **Local generators are the cycles whose class is a free generator.**  At a point `x` outside
`B`, a chain is a local generator exactly when it is a cycle at `x` of which every class of the
local homology module is a unique multiple. -/
theorem isLocalGenerator_iff_bijective (hx : x ∉ B) (g : TwistedChains X R (n + 1)) :
    IsLocalGenerator B x g ↔
      IsRelCycle B {x} g ∧ Function.Bijective fun a : R => a • localClass x g := by
  constructor
  · refine fun h => ⟨h.isRelCycle, fun a b hab => ?_, fun μ => ?_⟩
    · have hab' : localClass x (a • g) = localClass x (b • g) := by
        rw [localClass_smul hx a h.isRelCycle, localClass_smul hx b h.isRelCycle]
        exact hab
      rw [localClass_eq_iff hx (isRelCycle_smul a h.isRelCycle) (isRelCycle_smul b h.isRelCycle),
        ← sub_smul] at hab'
      exact sub_eq_zero.1 (h.eq_zero _ hab')
    · obtain ⟨z, hz, rfl⟩ := exists_localClass_eq hx μ
      obtain ⟨a, ha⟩ := h.exists_smul z hz
      refine ⟨a, ?_⟩
      rw [← localClass_eq_iff hx hz (isRelCycle_smul a h.isRelCycle),
        localClass_smul hx a h.isRelCycle] at ha
      exact ha.symm
  · rintro ⟨hg, hinj, hsurj⟩
    refine ⟨hg, fun z hz => ?_, fun a ha => hinj ?_⟩
    · obtain ⟨a, ha⟩ := hsurj (localClass x z)
      refine ⟨a, ?_⟩
      rw [← localClass_eq_iff hx hz (isRelCycle_smul a hg), localClass_smul hx a hg]
      exact ha.symm
    · have ha' : IsRelNull B {x} (a • g - (0 : R) • g) := by rwa [zero_smul, sub_zero]
      rw [← localClass_eq_iff hx (isRelCycle_smul a hg) (isRelCycle_smul 0 hg),
        localClass_smul hx a hg, localClass_smul hx 0 hg] at ha'
      exact ha'

section Chart

variable [T1Space X] (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (n + 1))))

include e

/-- **Local generators are the chains of local orientations.**  At a point `x` outside `B` with a
chart in dimension `n + 1`, a chain of that degree is a local generator exactly when it is a cycle
at `x` whose class is a local orientation, over every commutative ring. -/
theorem isLocalGenerator_iff (he : x ∈ e.source) (hx : x ∉ B) (g : TwistedChains X R (n + 1)) :
    IsLocalGenerator B x g ↔
      IsRelCycle B {x} g ∧ ∃ μ : LocalOrientation R (n + 1) X x, μ.val = localClass x g := by
  obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source R e he
    (finrank_euclideanSpace_fin (𝕜 := ℝ))
  rw [isLocalGenerator_iff_bijective hx, ← span_singleton_eq_top_iff_bijective_smul h₀]
  exact and_congr_right fun _ => ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨μ, h⟩ => h ▸ μ.span_eq_top⟩

/-- Every local orientation is the class of a local generator. -/
theorem exists_isLocalGenerator (he : x ∈ e.source) (hx : x ∉ B)
    (μ : LocalOrientation R (n + 1) X x) :
    ∃ g : TwistedChains X R (n + 1), IsLocalGenerator B x g ∧ localClass x g = μ.val := by
  obtain ⟨g, hg, h⟩ := exists_localClass_eq hx μ.val
  exact ⟨g, (isLocalGenerator_iff e he hx g).2 ⟨hg, μ, h.symm⟩, h⟩

end Chart

end Published2.Links.LocalGenerator
