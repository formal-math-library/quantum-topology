/-
The tree of pieces of Piccirillo's knot.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Base
import Canon.Lemmas.Knot.PiccirilloCycle.Structure
import Canon.Lemmas.Knot.PiccirilloCycle.Structure62
import Canon.Lemmas.Knot.PiccirilloCycle.Structure106
import Canon.Lemmas.Knot.PiccirilloCycle.Structure107
import Canon.Lemmas.Knot.PiccirilloCycle.Equations1
import Canon.Lemmas.Knot.PiccirilloCycle.Equations2
import Canon.Lemmas.Knot.PiccirilloCycle.Equations3
import Canon.Lemmas.Knot.PiccirilloCycle.Equations4
import Canon.Lemmas.Knot.PiccirilloCycle.Equations5
import Canon.Lemmas.Knot.PiccirilloCycle.Equations6
import Canon.Lemmas.Knot.PiccirilloCycle.Equations7
import Canon.Lemmas.Knot.PiccirilloCycle.Equations8
import Canon.Lemmas.Knot.PiccirilloCycle.Equations9
import Canon.Lemmas.Knot.PiccirilloCycle.Equations10
import Canon.Lemmas.Knot.PiccirilloCycle.Equations11
import Canon.Lemmas.Knot.PiccirilloCycle.Equations12
import Canon.Lemmas.Knot.PiccirilloCycle.Equations13
import Canon.Lemmas.Knot.PiccirilloCycle.Equations14
import Canon.Lemmas.Knot.PiccirilloCycle.Equations15
import Canon.Lemmas.Knot.PiccirilloCycle.Equations16
import Canon.Lemmas.Knot.PiccirilloCycle.Equations17
import Canon.Lemmas.Knot.PiccirilloCycle.Equations18
import Canon.Lemmas.Knot.PiccirilloCycle.Equations19
import Canon.Lemmas.Knot.PiccirilloCycle.Equations20

/-!
# The tree of pieces of Piccirillo's knot

* `Knot.PiccirilloCycle.isPiece108`: the whole diagram is a piece with one generator.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- The chains of crossing 52. -/
noncomputable def value0 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 52

/-- Crossing 52 is a piece. -/
theorem isPiece0 : IsPiece pointsPerm [52] layer0 value0 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 42. -/
noncomputable def value1 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 42

/-- Crossing 42 is a piece. -/
theorem isPiece1 : IsPiece pointsPerm [42] layer1 value1 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 41. -/
noncomputable def value2 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 41

/-- Crossing 41 is a piece. -/
theorem isPiece2 : IsPiece pointsPerm [41] layer2 value2 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 3. -/
noncomputable def value3 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer3 value1 value2

/-- Node 3 is a piece. -/
theorem isPiece3 :
    IsPiece pointsPerm [42, 41]
      layer3 value3 :=
  isPiece_node isPiece1 isPiece2 structure3
    (forall_lt_of_range' equations3_from0)

/-- The chains of crossing 7. -/
noncomputable def value4 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 7

/-- Crossing 7 is a piece. -/
theorem isPiece4 : IsPiece pointsPerm [7] layer4 value4 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 6. -/
noncomputable def value5 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 6

/-- Crossing 6 is a piece. -/
theorem isPiece5 : IsPiece pointsPerm [6] layer5 value5 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 6. -/
noncomputable def value6 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer6 value4 value5

/-- Node 6 is a piece. -/
theorem isPiece6 :
    IsPiece pointsPerm [7, 6]
      layer6 value6 :=
  isPiece_node isPiece4 isPiece5 structure6
    (forall_lt_of_range' equations6_from0)

/-- The chains of node 7. -/
noncomputable def value7 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer7 value3 value6

/-- Node 7 is a piece. -/
theorem isPiece7 :
    IsPiece pointsPerm [42, 41, 7, 6]
      layer7 value7 :=
  isPiece_node isPiece3 isPiece6 structure7
    (forall_lt_of_range' equations7_from0)

/-- The chains of crossing 9. -/
noncomputable def value8 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 9

/-- Crossing 9 is a piece. -/
theorem isPiece8 : IsPiece pointsPerm [9] layer8 value8 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 40. -/
noncomputable def value9 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 40

/-- Crossing 40 is a piece. -/
theorem isPiece9 : IsPiece pointsPerm [40] layer9 value9 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 10. -/
noncomputable def value10 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer10 value8 value9

/-- Node 10 is a piece. -/
theorem isPiece10 :
    IsPiece pointsPerm [9, 40]
      layer10 value10 :=
  isPiece_node isPiece8 isPiece9 structure10
    (forall_lt_of_range' equations10_from0)

/-- The chains of crossing 31. -/
noncomputable def value11 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 31

/-- Crossing 31 is a piece. -/
theorem isPiece11 : IsPiece pointsPerm [31] layer11 value11 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 8. -/
noncomputable def value12 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 8

/-- Crossing 8 is a piece. -/
theorem isPiece12 : IsPiece pointsPerm [8] layer12 value12 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 13. -/
noncomputable def value13 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer13 value11 value12

/-- Node 13 is a piece. -/
theorem isPiece13 :
    IsPiece pointsPerm [31, 8]
      layer13 value13 :=
  isPiece_node isPiece11 isPiece12 structure13
    (forall_lt_of_range' equations13_from0)

/-- The chains of node 14. -/
noncomputable def value14 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer14 value10 value13

/-- Node 14 is a piece. -/
theorem isPiece14 :
    IsPiece pointsPerm [9, 40, 31, 8]
      layer14 value14 :=
  isPiece_node isPiece10 isPiece13 structure14
    (forall_lt_of_range' equations14_from0)

/-- The chains of node 15. -/
noncomputable def value15 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer15 value7 value14

/-- Node 15 is a piece. -/
theorem isPiece15 :
    IsPiece pointsPerm [42, 41, 7, 6, 9, 40, 31, 8]
      layer15 value15 :=
  isPiece_node isPiece7 isPiece14 structure15
    (forall_lt_of_range' equations15_from0)

/-- The chains of node 16. -/
noncomputable def value16 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer16 value0 value15

/-- Node 16 is a piece. -/
theorem isPiece16 :
    IsPiece pointsPerm [52, 42, 41, 7, 6, 9, 40, 31, 8]
      layer16 value16 :=
  isPiece_node isPiece0 isPiece15 structure16
    (forall_lt_of_range' equations16_from0)

/-- The chains of crossing 32. -/
noncomputable def value17 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 32

/-- Crossing 32 is a piece. -/
theorem isPiece17 : IsPiece pointsPerm [32] layer17 value17 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 33. -/
noncomputable def value18 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 33

/-- Crossing 33 is a piece. -/
theorem isPiece18 : IsPiece pointsPerm [33] layer18 value18 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 19. -/
noncomputable def value19 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer19 value17 value18

/-- Node 19 is a piece. -/
theorem isPiece19 :
    IsPiece pointsPerm [32, 33]
      layer19 value19 :=
  isPiece_node isPiece17 isPiece18 structure19
    (forall_lt_of_range' equations19_from0)

/-- The chains of node 20. -/
noncomputable def value20 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer20 value16 value19

/-- Node 20 is a piece. -/
theorem isPiece20 :
    IsPiece pointsPerm [52, 42, 41, 7, 6, 9, 40, 31, 8, 32, 33]
      layer20 value20 :=
  isPiece_node isPiece16 isPiece19 structure20
    (forall_lt_of_range' equations20_from0)

/-- The chains of crossing 18. -/
noncomputable def value21 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 18

/-- Crossing 18 is a piece. -/
theorem isPiece21 : IsPiece pointsPerm [18] layer21 value21 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 19. -/
noncomputable def value22 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 19

/-- Crossing 19 is a piece. -/
theorem isPiece22 : IsPiece pointsPerm [19] layer22 value22 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 20. -/
noncomputable def value23 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 20

/-- Crossing 20 is a piece. -/
theorem isPiece23 : IsPiece pointsPerm [20] layer23 value23 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 24. -/
noncomputable def value24 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer24 value22 value23

/-- Node 24 is a piece. -/
theorem isPiece24 :
    IsPiece pointsPerm [19, 20]
      layer24 value24 :=
  isPiece_node isPiece22 isPiece23 structure24
    (forall_lt_of_range' equations24_from0)

/-- The chains of node 25. -/
noncomputable def value25 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer25 value21 value24

/-- Node 25 is a piece. -/
theorem isPiece25 :
    IsPiece pointsPerm [18, 19, 20]
      layer25 value25 :=
  isPiece_node isPiece21 isPiece24 structure25
    (forall_lt_of_range' equations25_from0)

/-- The chains of crossing 21. -/
noncomputable def value26 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 21

/-- Crossing 21 is a piece. -/
theorem isPiece26 : IsPiece pointsPerm [21] layer26 value26 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 5. -/
noncomputable def value27 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 5

/-- Crossing 5 is a piece. -/
theorem isPiece27 : IsPiece pointsPerm [5] layer27 value27 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 34. -/
noncomputable def value28 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 34

/-- Crossing 34 is a piece. -/
theorem isPiece28 : IsPiece pointsPerm [34] layer28 value28 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 29. -/
noncomputable def value29 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer29 value27 value28

/-- Node 29 is a piece. -/
theorem isPiece29 :
    IsPiece pointsPerm [5, 34]
      layer29 value29 :=
  isPiece_node isPiece27 isPiece28 structure29
    (forall_lt_of_range' equations29_from0)

/-- The chains of node 30. -/
noncomputable def value30 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer30 value26 value29

/-- Node 30 is a piece. -/
theorem isPiece30 :
    IsPiece pointsPerm [21, 5, 34]
      layer30 value30 :=
  isPiece_node isPiece26 isPiece29 structure30
    (forall_lt_of_range' equations30_from0)

/-- The chains of node 31. -/
noncomputable def value31 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer31 value25 value30

/-- Node 31 is a piece. -/
theorem isPiece31 :
    IsPiece pointsPerm [18, 19, 20, 21, 5, 34]
      layer31 value31 :=
  isPiece_node isPiece25 isPiece30 structure31
    (forall_lt_of_range' equations31_from0)

/-- The chains of node 32. -/
noncomputable def value32 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer32 value20 value31

/-- Node 32 is a piece. -/
theorem isPiece32 :
    IsPiece pointsPerm [52, 42, 41, 7, 6, 9, 40, 31, 8, 32, 33, 18, 19, 20,
      21, 5, 34]
      layer32 value32 :=
  isPiece_node isPiece20 isPiece31 structure32
    (forall_lt_append
    (forall_lt_append
    (forall_lt_of_range' equations32_from0)
      equations32_from18)
      equations32_from34)

/-- The chains of crossing 39. -/
noncomputable def value33 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 39

/-- Crossing 39 is a piece. -/
theorem isPiece33 : IsPiece pointsPerm [39] layer33 value33 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 22. -/
noncomputable def value34 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 22

/-- Crossing 22 is a piece. -/
theorem isPiece34 : IsPiece pointsPerm [22] layer34 value34 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 35. -/
noncomputable def value35 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer35 value33 value34

/-- Node 35 is a piece. -/
theorem isPiece35 :
    IsPiece pointsPerm [39, 22]
      layer35 value35 :=
  isPiece_node isPiece33 isPiece34 structure35
    (forall_lt_of_range' equations35_from0)

/-- The chains of crossing 10. -/
noncomputable def value36 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 10

/-- Crossing 10 is a piece. -/
theorem isPiece36 : IsPiece pointsPerm [10] layer36 value36 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 11. -/
noncomputable def value37 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 11

/-- Crossing 11 is a piece. -/
theorem isPiece37 : IsPiece pointsPerm [11] layer37 value37 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 38. -/
noncomputable def value38 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer38 value36 value37

/-- Node 38 is a piece. -/
theorem isPiece38 :
    IsPiece pointsPerm [10, 11]
      layer38 value38 :=
  isPiece_node isPiece36 isPiece37 structure38
    (forall_lt_of_range' equations38_from0)

/-- The chains of node 39. -/
noncomputable def value39 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer39 value35 value38

/-- Node 39 is a piece. -/
theorem isPiece39 :
    IsPiece pointsPerm [39, 22, 10, 11]
      layer39 value39 :=
  isPiece_node isPiece35 isPiece38 structure39
    (forall_lt_of_range' equations39_from0)

/-- The chains of crossing 51. -/
noncomputable def value40 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 51

/-- Crossing 51 is a piece. -/
theorem isPiece40 : IsPiece pointsPerm [51] layer40 value40 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 50. -/
noncomputable def value41 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 50

/-- Crossing 50 is a piece. -/
theorem isPiece41 : IsPiece pointsPerm [50] layer41 value41 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 49. -/
noncomputable def value42 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 49

/-- Crossing 49 is a piece. -/
theorem isPiece42 : IsPiece pointsPerm [49] layer42 value42 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 43. -/
noncomputable def value43 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer43 value41 value42

/-- Node 43 is a piece. -/
theorem isPiece43 :
    IsPiece pointsPerm [50, 49]
      layer43 value43 :=
  isPiece_node isPiece41 isPiece42 structure43
    (forall_lt_of_range' equations43_from0)

/-- The chains of node 44. -/
noncomputable def value44 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer44 value40 value43

/-- Node 44 is a piece. -/
theorem isPiece44 :
    IsPiece pointsPerm [51, 50, 49]
      layer44 value44 :=
  isPiece_node isPiece40 isPiece43 structure44
    (forall_lt_of_range' equations44_from0)

/-- The chains of crossing 38. -/
noncomputable def value45 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 38

/-- Crossing 38 is a piece. -/
theorem isPiece45 : IsPiece pointsPerm [38] layer45 value45 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 37. -/
noncomputable def value46 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 37

/-- Crossing 37 is a piece. -/
theorem isPiece46 : IsPiece pointsPerm [37] layer46 value46 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 23. -/
noncomputable def value47 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 23

/-- Crossing 23 is a piece. -/
theorem isPiece47 : IsPiece pointsPerm [23] layer47 value47 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 48. -/
noncomputable def value48 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer48 value46 value47

/-- Node 48 is a piece. -/
theorem isPiece48 :
    IsPiece pointsPerm [37, 23]
      layer48 value48 :=
  isPiece_node isPiece46 isPiece47 structure48
    (forall_lt_of_range' equations48_from0)

/-- The chains of node 49. -/
noncomputable def value49 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer49 value45 value48

/-- Node 49 is a piece. -/
theorem isPiece49 :
    IsPiece pointsPerm [38, 37, 23]
      layer49 value49 :=
  isPiece_node isPiece45 isPiece48 structure49
    (forall_lt_of_range' equations49_from0)

/-- The chains of crossing 36. -/
noncomputable def value50 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 36

/-- Crossing 36 is a piece. -/
theorem isPiece50 : IsPiece pointsPerm [36] layer50 value50 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 51. -/
noncomputable def value51 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer51 value49 value50

/-- Node 51 is a piece. -/
theorem isPiece51 :
    IsPiece pointsPerm [38, 37, 23, 36]
      layer51 value51 :=
  isPiece_node isPiece49 isPiece50 structure51
    (forall_lt_of_range' equations51_from0)

/-- The chains of node 52. -/
noncomputable def value52 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer52 value44 value51

/-- Node 52 is a piece. -/
theorem isPiece52 :
    IsPiece pointsPerm [51, 50, 49, 38, 37, 23, 36]
      layer52 value52 :=
  isPiece_node isPiece44 isPiece51 structure52
    (forall_lt_of_range' equations52_from0)

/-- The chains of node 53. -/
noncomputable def value53 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer53 value39 value52

/-- Node 53 is a piece. -/
theorem isPiece53 :
    IsPiece pointsPerm [39, 22, 10, 11, 51, 50, 49, 38, 37, 23, 36]
      layer53 value53 :=
  isPiece_node isPiece39 isPiece52 structure53
    (forall_lt_of_range' equations53_from0)

/-- The chains of crossing 24. -/
noncomputable def value54 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 24

/-- Crossing 24 is a piece. -/
theorem isPiece54 : IsPiece pointsPerm [24] layer54 value54 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 30. -/
noncomputable def value55 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 30

/-- Crossing 30 is a piece. -/
theorem isPiece55 : IsPiece pointsPerm [30] layer55 value55 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 29. -/
noncomputable def value56 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 29

/-- Crossing 29 is a piece. -/
theorem isPiece56 : IsPiece pointsPerm [29] layer56 value56 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 12. -/
noncomputable def value57 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 12

/-- Crossing 12 is a piece. -/
theorem isPiece57 : IsPiece pointsPerm [12] layer57 value57 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 58. -/
noncomputable def value58 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer58 value56 value57

/-- Node 58 is a piece. -/
theorem isPiece58 :
    IsPiece pointsPerm [29, 12]
      layer58 value58 :=
  isPiece_node isPiece56 isPiece57 structure58
    (forall_lt_of_range' equations58_from0)

/-- The chains of node 59. -/
noncomputable def value59 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer59 value55 value58

/-- Node 59 is a piece. -/
theorem isPiece59 :
    IsPiece pointsPerm [30, 29, 12]
      layer59 value59 :=
  isPiece_node isPiece55 isPiece58 structure59
    (forall_lt_of_range' equations59_from0)

/-- The chains of node 60. -/
noncomputable def value60 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer60 value54 value59

/-- Node 60 is a piece. -/
theorem isPiece60 :
    IsPiece pointsPerm [24, 30, 29, 12]
      layer60 value60 :=
  isPiece_node isPiece54 isPiece59 structure60
    (forall_lt_of_range' equations60_from0)

/-- The chains of node 61. -/
noncomputable def value61 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer61 value53 value60

/-- Node 61 is a piece. -/
theorem isPiece61 :
    IsPiece pointsPerm [39, 22, 10, 11, 51, 50, 49, 38, 37, 23, 36, 24, 30, 29,
      12]
      layer61 value61 :=
  isPiece_node isPiece53 isPiece60 structure61
    (forall_lt_of_range' equations61_from0)

/-- The chains of node 62. -/
noncomputable def value62 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer62 value32 value61

/-- Node 62 is a piece. -/
theorem isPiece62 :
    IsPiece pointsPerm [52, 42, 41, 7, 6, 9, 40, 31, 8, 32, 33, 18, 19, 20,
      21, 5, 34, 39, 22, 10, 11, 51, 50, 49, 38, 37, 23, 36,
      24, 30, 29, 12]
      layer62 value62 :=
  isPiece_node isPiece32 isPiece61 structure62
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_of_range' equations62_from0)
      equations62_from4)
      equations62_from6)
      equations62_from9)
      equations62_from11)
      equations62_from13)
      equations62_from16)
      equations62_from20)
      equations62_from23)
      equations62_from24)
      equations62_from26)
      equations62_from30)

/-- The chains of crossing 53. -/
noncomputable def value63 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 53

/-- Crossing 53 is a piece. -/
theorem isPiece63 : IsPiece pointsPerm [53] layer63 value63 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 43. -/
noncomputable def value64 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 43

/-- Crossing 43 is a piece. -/
theorem isPiece64 : IsPiece pointsPerm [43] layer64 value64 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 65. -/
noncomputable def value65 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer65 value63 value64

/-- Node 65 is a piece. -/
theorem isPiece65 :
    IsPiece pointsPerm [53, 43]
      layer65 value65 :=
  isPiece_node isPiece63 isPiece64 structure65
    (forall_lt_of_range' equations65_from0)

/-- The chains of crossing 17. -/
noncomputable def value66 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 17

/-- Crossing 17 is a piece. -/
theorem isPiece66 : IsPiece pointsPerm [17] layer66 value66 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 1. -/
noncomputable def value67 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 1

/-- Crossing 1 is a piece. -/
theorem isPiece67 : IsPiece pointsPerm [1] layer67 value67 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 35. -/
noncomputable def value68 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 35

/-- Crossing 35 is a piece. -/
theorem isPiece68 : IsPiece pointsPerm [35] layer68 value68 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 69. -/
noncomputable def value69 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer69 value67 value68

/-- Node 69 is a piece. -/
theorem isPiece69 :
    IsPiece pointsPerm [1, 35]
      layer69 value69 :=
  isPiece_node isPiece67 isPiece68 structure69
    (forall_lt_of_range' equations69_from0)

/-- The chains of node 70. -/
noncomputable def value70 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer70 value66 value69

/-- Node 70 is a piece. -/
theorem isPiece70 :
    IsPiece pointsPerm [17, 1, 35]
      layer70 value70 :=
  isPiece_node isPiece66 isPiece69 structure70
    (forall_lt_of_range' equations70_from0)

/-- The chains of node 71. -/
noncomputable def value71 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer71 value65 value70

/-- Node 71 is a piece. -/
theorem isPiece71 :
    IsPiece pointsPerm [53, 43, 17, 1, 35]
      layer71 value71 :=
  isPiece_node isPiece65 isPiece70 structure71
    (forall_lt_of_range' equations71_from0)

/-- The chains of crossing 4. -/
noncomputable def value72 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 4

/-- Crossing 4 is a piece. -/
theorem isPiece72 : IsPiece pointsPerm [4] layer72 value72 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 2. -/
noncomputable def value73 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 2

/-- Crossing 2 is a piece. -/
theorem isPiece73 : IsPiece pointsPerm [2] layer73 value73 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 48. -/
noncomputable def value74 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 48

/-- Crossing 48 is a piece. -/
theorem isPiece74 : IsPiece pointsPerm [48] layer74 value74 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 75. -/
noncomputable def value75 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer75 value73 value74

/-- Node 75 is a piece. -/
theorem isPiece75 :
    IsPiece pointsPerm [2, 48]
      layer75 value75 :=
  isPiece_node isPiece73 isPiece74 structure75
    (forall_lt_of_range' equations75_from0)

/-- The chains of node 76. -/
noncomputable def value76 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer76 value72 value75

/-- Node 76 is a piece. -/
theorem isPiece76 :
    IsPiece pointsPerm [4, 2, 48]
      layer76 value76 :=
  isPiece_node isPiece72 isPiece75 structure76
    (forall_lt_of_range' equations76_from0)

/-- The chains of crossing 47. -/
noncomputable def value77 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 47

/-- Crossing 47 is a piece. -/
theorem isPiece77 : IsPiece pointsPerm [47] layer77 value77 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 3. -/
noncomputable def value78 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 3

/-- Crossing 3 is a piece. -/
theorem isPiece78 : IsPiece pointsPerm [3] layer78 value78 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 13. -/
noncomputable def value79 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 13

/-- Crossing 13 is a piece. -/
theorem isPiece79 : IsPiece pointsPerm [13] layer79 value79 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 80. -/
noncomputable def value80 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer80 value78 value79

/-- Node 80 is a piece. -/
theorem isPiece80 :
    IsPiece pointsPerm [3, 13]
      layer80 value80 :=
  isPiece_node isPiece78 isPiece79 structure80
    (forall_lt_of_range' equations80_from0)

/-- The chains of node 81. -/
noncomputable def value81 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer81 value77 value80

/-- Node 81 is a piece. -/
theorem isPiece81 :
    IsPiece pointsPerm [47, 3, 13]
      layer81 value81 :=
  isPiece_node isPiece77 isPiece80 structure81
    (forall_lt_of_range' equations81_from0)

/-- The chains of node 82. -/
noncomputable def value82 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer82 value76 value81

/-- Node 82 is a piece. -/
theorem isPiece82 :
    IsPiece pointsPerm [4, 2, 48, 47, 3, 13]
      layer82 value82 :=
  isPiece_node isPiece76 isPiece81 structure82
    (forall_lt_of_range' equations82_from0)

/-- The chains of crossing 46. -/
noncomputable def value83 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 46

/-- Crossing 46 is a piece. -/
theorem isPiece83 : IsPiece pointsPerm [46] layer83 value83 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 14. -/
noncomputable def value84 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 14

/-- Crossing 14 is a piece. -/
theorem isPiece84 : IsPiece pointsPerm [14] layer84 value84 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 85. -/
noncomputable def value85 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer85 value83 value84

/-- Node 85 is a piece. -/
theorem isPiece85 :
    IsPiece pointsPerm [46, 14]
      layer85 value85 :=
  isPiece_node isPiece83 isPiece84 structure85
    (forall_lt_of_range' equations85_from0)

/-- The chains of crossing 45. -/
noncomputable def value86 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 45

/-- Crossing 45 is a piece. -/
theorem isPiece86 : IsPiece pointsPerm [45] layer86 value86 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 15. -/
noncomputable def value87 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 15

/-- Crossing 15 is a piece. -/
theorem isPiece87 : IsPiece pointsPerm [15] layer87 value87 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 88. -/
noncomputable def value88 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer88 value86 value87

/-- Node 88 is a piece. -/
theorem isPiece88 :
    IsPiece pointsPerm [45, 15]
      layer88 value88 :=
  isPiece_node isPiece86 isPiece87 structure88
    (forall_lt_of_range' equations88_from0)

/-- The chains of node 89. -/
noncomputable def value89 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer89 value85 value88

/-- Node 89 is a piece. -/
theorem isPiece89 :
    IsPiece pointsPerm [46, 14, 45, 15]
      layer89 value89 :=
  isPiece_node isPiece85 isPiece88 structure89
    (forall_lt_of_range' equations89_from0)

/-- The chains of crossing 28. -/
noncomputable def value90 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 28

/-- Crossing 28 is a piece. -/
theorem isPiece90 : IsPiece pointsPerm [28] layer90 value90 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 25. -/
noncomputable def value91 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 25

/-- Crossing 25 is a piece. -/
theorem isPiece91 : IsPiece pointsPerm [25] layer91 value91 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 92. -/
noncomputable def value92 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer92 value90 value91

/-- Node 92 is a piece. -/
theorem isPiece92 :
    IsPiece pointsPerm [28, 25]
      layer92 value92 :=
  isPiece_node isPiece90 isPiece91 structure92
    (forall_lt_of_range' equations92_from0)

/-- The chains of crossing 54. -/
noncomputable def value93 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 54

/-- Crossing 54 is a piece. -/
theorem isPiece93 : IsPiece pointsPerm [54] layer93 value93 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 0. -/
noncomputable def value94 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 0

/-- Crossing 0 is a piece. -/
theorem isPiece94 : IsPiece pointsPerm [0] layer94 value94 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 95. -/
noncomputable def value95 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer95 value93 value94

/-- Node 95 is a piece. -/
theorem isPiece95 :
    IsPiece pointsPerm [54, 0]
      layer95 value95 :=
  isPiece_node isPiece93 isPiece94 structure95
    (forall_lt_of_range' equations95_from0)

/-- The chains of crossing 16. -/
noncomputable def value96 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 16

/-- Crossing 16 is a piece. -/
theorem isPiece96 : IsPiece pointsPerm [16] layer96 value96 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 44. -/
noncomputable def value97 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 44

/-- Crossing 44 is a piece. -/
theorem isPiece97 : IsPiece pointsPerm [44] layer97 value97 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 98. -/
noncomputable def value98 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer98 value96 value97

/-- Node 98 is a piece. -/
theorem isPiece98 :
    IsPiece pointsPerm [16, 44]
      layer98 value98 :=
  isPiece_node isPiece96 isPiece97 structure98
    (forall_lt_of_range' equations98_from0)

/-- The chains of crossing 26. -/
noncomputable def value99 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 26

/-- Crossing 26 is a piece. -/
theorem isPiece99 : IsPiece pointsPerm [26] layer99 value99 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of crossing 27. -/
noncomputable def value100 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  leafValue 27

/-- Crossing 27 is a piece. -/
theorem isPiece100 : IsPiece pointsPerm [27] layer100 value100 :=
  isPiece_crossing (by decide +kernel)

/-- The chains of node 101. -/
noncomputable def value101 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer101 value99 value100

/-- Node 101 is a piece. -/
theorem isPiece101 :
    IsPiece pointsPerm [26, 27]
      layer101 value101 :=
  isPiece_node isPiece99 isPiece100 structure101
    (forall_lt_of_range' equations101_from0)

/-- The chains of node 102. -/
noncomputable def value102 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer102 value98 value101

/-- Node 102 is a piece. -/
theorem isPiece102 :
    IsPiece pointsPerm [16, 44, 26, 27]
      layer102 value102 :=
  isPiece_node isPiece98 isPiece101 structure102
    (forall_lt_of_range' equations102_from0)

/-- The chains of node 103. -/
noncomputable def value103 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer103 value95 value102

/-- Node 103 is a piece. -/
theorem isPiece103 :
    IsPiece pointsPerm [54, 0, 16, 44, 26, 27]
      layer103 value103 :=
  isPiece_node isPiece95 isPiece102 structure103
    (forall_lt_of_range' equations103_from0)

/-- The chains of node 104. -/
noncomputable def value104 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer104 value92 value103

/-- Node 104 is a piece. -/
theorem isPiece104 :
    IsPiece pointsPerm [28, 25, 54, 0, 16, 44, 26, 27]
      layer104 value104 :=
  isPiece_node isPiece92 isPiece103 structure104
    (forall_lt_of_range' equations104_from0)

/-- The chains of node 105. -/
noncomputable def value105 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer105 value89 value104

/-- Node 105 is a piece. -/
theorem isPiece105 :
    IsPiece pointsPerm [46, 14, 45, 15, 28, 25, 54, 0, 16, 44, 26, 27]
      layer105 value105 :=
  isPiece_node isPiece89 isPiece104 structure105
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_of_range' equations105_from0)
      equations105_from32)
      equations105_from52)
      equations105_from69)
      equations105_from91)

/-- The chains of node 106. -/
noncomputable def value106 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer106 value82 value105

/-- Node 106 is a piece. -/
theorem isPiece106 :
    IsPiece pointsPerm [4, 2, 48, 47, 3, 13, 46, 14, 45, 15, 28, 25, 54, 0,
      16, 44, 26, 27]
      layer106 value106 :=
  isPiece_node isPiece82 isPiece105 structure106
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_of_range' equations106_from0)
      equations106_from36)
      equations106_from84)
      equations106_from122)
      equations106_from152)
      equations106_from175)
      equations106_from193)
      equations106_from208)

/-- The chains of node 107. -/
noncomputable def value107 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer107 value71 value106

/-- Node 107 is a piece. -/
theorem isPiece107 :
    IsPiece pointsPerm [53, 43, 17, 1, 35, 4, 2, 48, 47, 3, 13, 46, 14, 45,
      15, 28, 25, 54, 0, 16, 44, 26, 27]
      layer107 value107 :=
  isPiece_node isPiece71 isPiece106 structure107
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_append
    (forall_lt_of_range' equations107_from0)
      equations107_from5)
      equations107_from11)
      equations107_from16)
      equations107_from23)
      equations107_from30)
      equations107_from37)
      equations107_from46)
      equations107_from51)
      equations107_from55)

/-- The chains of node 108. -/
noncomputable def value108 : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ :=
  glue layer108 value62 value107

/-- Node 108 is a piece. -/
theorem isPiece108 :
    IsPiece pointsPerm [52, 42, 41, 7, 6, 9, 40, 31, 8, 32, 33, 18, 19, 20,
      21, 5, 34, 39, 22, 10, 11, 51, 50, 49, 38, 37, 23, 36,
      24, 30, 29, 12, 53, 43, 17, 1, 35, 4, 2, 48, 47, 3,
      13, 46, 14, 45, 15, 28, 25, 54, 0, 16, 44, 26, 27]
      layer108 value108 :=
  isPiece_node isPiece62 isPiece107 structure108
    (forall_lt_of_range' equations108_from0)

end PiccirilloCycle

end Knot
