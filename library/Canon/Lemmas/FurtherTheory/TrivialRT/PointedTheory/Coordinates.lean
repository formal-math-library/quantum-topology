import Canon.DefectTQFT.Bord.Points
import Canon.DefectTQFT.TrivialRT.PointedTheory
import Canon.Lemmas.FurtherTheory.TrivialRT.AddPoints
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerTheory

/-!
# The trivial theory in the coordinates of the theory without points

A theory on the data with points is the trivial Reshetikhin–Turaev theory when its restriction to
bordisms without points is the theory without points and the balls around points have the states of
their labels.

* `DefectTQFT.isTrivialRTTheory_of_isEulerRTTheory`: this criterion.
-/

universe u

open CategoryTheory DefectTQFT.StratifiedComplex FurtherTheory

namespace DefectTQFT

open Ribbonisation

/-- The two ways to say that a bordism is the ball around a point agree. -/
theorem isPointBall_iff {D : DefectData.{u} 3} {S : DefectObj D}
    {B : DefectBordism (DefectObj.empty D) S} {x : D.Label 0} {ε : ℤˣ} :
    IsPointBall B x ε ↔ FurtherTheory.IsPointBall B x ε := by
  refine exists_congr fun a => ⟨fun ⟨ha, hε, h⟩ => ⟨⟨mem_faces.2 (by rw [ha]; rfl), fun s hs => ?_,
    fun s hs hsa => ?_⟩, ha, hε, fun s hs has => (h s (nonempty_of_mem_faces hs) has).2 hs⟩,
    fun ⟨hc, ha, hε, h⟩ => ⟨ha, hε, fun s hs has => ⟨?_, fun hs => h s hs has⟩⟩⟩
  · by_cases has : a ∈ s
    · rwa [Finset.insert_eq_of_mem has]
    · rw [mem_faces, (h s (nonempty_of_mem_faces hs) has).1]
      exact hs
  · by_cases has : a ∈ s
    · rw [Finset.insert_eq_of_mem has]
    · exact (h s (nonempty_of_mem_faces hs) has).1
  · by_cases hsf : s ∈ B.complex.faces
    · exact hc.label_insert s hsf fun h => has (h ▸ Finset.mem_singleton_self a)
    · rw [Option.not_isSome_iff_eq_none.1 hsf, ← Option.not_isSome_iff_eq_none]
      exact fun h => hsf (B.complex.isSome_of_subset h (Finset.subset_insert a s) hs)

variable {k : Type u} [Field k]

/-- A surface in the data with points is the one to which the labels of points are added. -/
theorem PointedSurface.eq_obj {S : DefectObj (eulerRTData k)} :
    ∀ X : PointedSurface S, X = ⟨(addPoints k).obj S, rfl⟩
  | ⟨⟨_, _⟩, rfl⟩ => rfl

variable {Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{u} k}

/-- The coordinates of such a surface, from those of the one to which the labels are added. -/
theorem PointedSurface.coordinates_eq
    (ι : ∀ {S : DefectObj (eulerRTData k)} (X : PointedSurface S), EndFraming S.complex →
      Z.obj X.1 →ₗ[k] (EndColouring S.complex → k))
    {S : DefectObj (eulerRTData k)} (X : PointedSurface S) (μ : EndFraming S.complex) (v) :
    ι X μ v = ι ⟨(addPoints k).obj S, rfl⟩ μ ((Z.map (DefectMap.objIso X.2.symm).hom).hom v) := by
  obtain rfl := X.eq_obj
  exact congrArg (ι _ μ) (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((congrArg Z.map (DefectMap.objIso_self_hom rfl)).trans (Z.map_id _))) v).symm

variable [Z.Braided]

/-- A theory is the trivial one when it is so on bordisms without points and the balls around points
have the states of their labels. -/
theorem isTrivialRTTheory_of_isEulerRTTheory
    {ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
      ((addPoints k).functor ⋙ Z).obj X →ₗ[k] (EndColouring X.complex → k)}
    (hι : IsEulerRTTheory ((addPoints k).functor ⋙ Z) ι)
    (hball : ∀ (x : SignedPointDefect k) (ε : ℤˣ) (S : DefectObj (eulerRTData k))
      (B : DefectBordism (DefectObj.empty (trivialRTData k)) ((addPoints k).obj S)),
      FurtherTheory.IsPointBall B x ε → ∀ hS μ, ι S μ (stateOf Z B) = (x.1 ε).state S hS μ) :
    IsTrivialRTTheory Z := by
  obtain ⟨hinj, hrange, hmap, hprod⟩ := hι
  let κ {S : DefectObj (eulerRTData k)} : ∀ X : PointedSurface S,
      EndFraming S.complex → Z.obj X.1 →ₗ[k] (EndColouring S.complex → k)
    | ⟨⟨_, _⟩, rfl⟩ => ι S
  have hV {S T : DefectObj (eulerRTData k)} {W : DefectBordism S T}
      {V : DefectBordism ((addPoints k).obj S) ((addPoints k).obj T)}
      (h : V.toPrebordism = ((addPoints k).bordism W).toPrebordism) :
      V = (addPoints k).bordism W := by
    cases V
    cases h
    rfl
  refine ⟨κ, fun | ⟨⟨_, _⟩, rfl⟩ => hinj _, fun | ⟨⟨_, _⟩, rfl⟩ => hrange _, fun
    | ⟨⟨_, _⟩, rfl⟩, ⟨⟨_, _⟩, rfl⟩, μ, ν, W, d, V, h, z => hV h ▸ hmap _ _ μ ν W d z, fun
    | ⟨⟨_, _⟩, rfl⟩, ⟨⟨_, _⟩, rfl⟩, h, μ, ν, ρ, a, b, c, h₁, h₂, y, z => ?_, fun
    | x, ε, ⟨⟨_, _⟩, rfl⟩, B, hB => hball x ε _ B (isPointBall_iff.1 hB)⟩
  exact (congrFun (PointedSurface.coordinates_eq κ ⟨_, h⟩ ρ _) c).trans
    (hprod _ _ μ ν ρ a b c h₁ h₂ y z)

end DefectTQFT
